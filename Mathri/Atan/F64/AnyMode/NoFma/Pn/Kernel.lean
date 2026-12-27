/-
The kernels of the programs on `x·S(x²)` without FMA when each operation rounds in the mode `m`: the
checks of the rows of `Mathri.Atan.F64.NoFma.GeoSpec`, with the bounds that hold in every mode
(`Mathri.IR.SL.absRunM`), and what a table that passes gives.

* `ker8M`, `ker8cM`: the high and low parts `h`, `l` of the last sum (`HL`), for the tight programs;
* `ker4M`, `ker4cM`: the loose kernels, within a relative `1/D`.
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.Pn.Red
public import Mathri.Atan.F64.AnyMode.NoFma.Pn.Fn
public import Mathri.IR.SL.Mode

@[expose] public section

namespace Mathri.Atan.F64.AnyMode.NoFma.Pn

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Atan.Geo Mathri.ArcGeo FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- `mid` on `t`, the row `ws` and the values `zs` before it, in any mode. -/
def runNM (R T E : ℕ) (zs : List SL.AV) (mid : List SL.Op) (ws : List ℕ) : Option (List SL.AV) :=
  (avWs ws.reverse).bind fun as => SL.absRunM (cfgR R) mid (avTE T E :: (as ++ (zs ++ [avX 0])))

/-- The error of `t` from the halves of `x`, times `2^256`. -/
def eTsM (T : ℕ) : ℕ := (5 * T) >>> 53 + (2 ^ 184 + 1)

/-- The error of `t = x·x - w`. -/
def eTM (T w : ℕ) : ℕ := ((num 64 w).natAbs * 2 ^ 192 + 5 * T) >>> 52 + 2 ^ 177

/-- `xh·c_0`, exact, and `(x - xh)·c_0`, in any mode. -/
def avPM (c : ℕ) : List SL.AV :=
  [{ m := c >>> 25 + 1, l := 0, e := c >>> 76 + 1, p := 1, g := 1074 },
    { m := c, l := 0, e := 0, p := 1, g := 1074 }]

/-- `asin`: `p + f` within `x·c_0/D` and `f` below `x·c_0/64`. -/
def rowOK8M (A : Anch) (D p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && c0OK c0 &&
    Poly.forceN (tM A p (num 64 w)) fun T =>
      (match runNM (2 ^ 256) T (eTsM T) (avPM (num 256 c0).toNat) mid8n ws with
      | some (L :: _) => decide (L.p = 1) && decide (((L.e : ℤ) + rowB A p w (c0 :: cs)) * D ≤ num 256 c0) &&
          decide (((L.m : ℤ) + L.e) * 64 ≤ num 256 c0)
      | _ => false)
  | _ => false

/-- `acos`: `s + f` within `arccos x/D`, and `f` below `s/64`. -/
def rowOK8cM (A : Anch) (D p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && c0OK c0 &&
    Poly.forceN (tM A p (num 64 w)) fun T =>
      (match runNM (rowR A p) T (eTsM T) (avPM (num 256 c0).toNat) mid8nc ws with
      | some (L :: _ :: _ :: _ :: s :: _) => decide (L.p = 0) && decide (s.p = 0) &&
          decide ((L.m + L.e) * 64 ≤ s.l) &&
          Poly.forceN (L.e + rowB A p w (c0 :: cs) + 2 ^ 166) fun E =>
            decide (E * D + E + L.m + L.e ≤ s.l)
      | _ => false)
  | _ => false

/-- The loose tier of `asin`: `y` within `f/D`. -/
def rowOK4M (A : Anch) (D p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: cs => wsOK A w cs &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runNM (2 ^ 256) T (eTM T w) [avH 0] mid4n ws with
      | some (y :: _) => decide (y.p = 1) && decide ((y.e + rowB A p w cs) * (D + 1) ≤ y.l)
      | _ => false)
  | _ => false

/-- The loose tier of `acos`. -/
def rowOK4cM (A : Anch) (D p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: cs => wsOK A w cs &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runNM (rowR A p) T (eTM T w) [avH 0] mid4nc ws with
      | some (y :: _) => decide (y.p = 0) && decide ((y.e + rowB A p w cs + 2 ^ 203) * (D + 1) ≤ y.l)
      | _ => false)
  | _ => false

/-! ## The analysis -/

private theorem goods_ws2 {ρ : ℝ} {bs : List SL.AV} {ys : List Binary64} {Ys : List ℝ}
    (hx : SL.Goods ρ bs ys Ys) : ∀ {ws : List ℕ} {as : List SL.AV}, avWs ws = some as →
      SL.Goods ρ (as ++ bs) (ws.map SL.word ++ ys) (ws.map (fun w => val (SL.word w)) ++ Ys)
  | [], as, h => by
    obtain rfl := Option.some.inj h; exact hx
  | w :: ws, as, h => by
    simp only [avWs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, bs, hb, rfl⟩ := h
    exact ⟨SL.cst_good w ha, goods_ws2 hx hb⟩

theorem runNM_good (m : Mode) {R T E : ℕ} {zs : List SL.AV} {mid : List SL.Op} {ws : List ℕ}
    {as : List SL.AV} (h : runNM R T E zs mid ws = some as) {x t : Binary64} (fx : Fin64 x)
    (ft : Fin64 t) (hx1 : |val x| ≤ 1) (hx0 : 1 / 2 ^ 60 ≤ |val x|)
    (hR : |val x| * 2 ^ 256 ≤ R) {τ : ℝ} (hτ : |τ| * 2 ^ 256 ≤ T) (ht : |val t - τ| * 2 ^ 256 ≤ E)
    {zv : List Binary64} {zi : List ℝ}
    (hz : ∀ {b : SL.AV} {y : Binary64} {Y : ℝ}, b.Good |val x| y Y →
      SL.Goods |val x| (zs ++ [b]) (zv ++ [y]) (zi ++ [Y])) :
    SL.Goods |val x| as (SL.runM m mid (startN ws t zv x))
      (SL.irunM m mid (startN ws t zv x) (startNI ws τ zi (val x))) := by
  simp only [runNM, Option.bind_eq_some_iff] at h
  obtain ⟨bs, hb, h⟩ := h
  have hSe := SL.S_eq
  have hX : (avX 0).Good |val x| x (val x) := by
    refine ⟨fx, ⟨?_, ?_, ?_, fun h => absurd h (by simp [avX])⟩⟩
    · simp only [avX, pow_one, Nat.add_zero]; rw [hSe]; push_cast
      exact le_of_eq (by ring)
    · simp only [avX, pow_one, Nat.add_zero]; rw [hSe]; push_cast
      exact le_of_eq (by ring)
    · simp [avX]
  have hT : (avTE T E).Good |val x| t τ := by
    refine ⟨ft, ⟨?_, ?_, ?_, fun h => absurd h (by simp [avTE])⟩⟩
    · simp only [avTE, pow_zero, mul_one]; rw [hSe]; exact hτ
    · simp only [avTE, Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le
    · simp only [avTE, pow_zero, mul_one]; rw [hSe]; exact ht
  have ok : (cfgR R).Ok |val x| := by
    refine ⟨abs_nonneg _, hx1, by rw [hSe]; exact hR, .inr ?_⟩
    simp only [cfgR]
    have := mul_le_mul_of_nonneg_right hx0 (by positivity : (0 : ℝ) ≤ 2 ^ 60)
    norm_num at this ⊢; exact this
  have hG := goods_ws2 (hz hX) hb
  have hG' : SL.Goods |val x| (avTE T E :: (bs ++ (zs ++ [avX 0]))) (startN ws t zv x)
      (startNI ws τ zi (val x)) := ⟨hT, hG⟩
  exact SL.absRunM_good m ok mid hG' h

/-- The row an input of the fast path reads, and what holds there. -/
theorem row_factsM (m : Mode) {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {ok : ℕ → List ℕ → Bool} {cs : List Col} (hT : TabOKc A ok cs)
    (hok : ∀ p w ws, ok p (w :: ws) = true → wsOK A w ws = true) (hl : 1 ≤ cs.length)
    {x : Binary64} (fx : Fin64 x) (hx : val x ^ 2 ≤ xMax true) :
    ∃ p w ws, (w :: ws).length = cs.length ∧ ok p (w :: ws) = true ∧
      (cs.map (·.at (rowJ true (uM m x)))) = (w :: ws).map SL.word ∧ wsOK A w ws = true ∧
      |val x| * 2 ^ 256 ≤ rowR A p ∧ Fin64 (SL.word w) ∧ |val (SL.word w)| ≤ 65536 ∧
      |val x ^ 2 - val (SL.word w)| * 2 ^ 256 ≤ tM A p (num 64 w) ∧
      |val x * pv (ws.map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w)) -
        Real.arcsin (val x)| * 2 ^ 256 ≤ rowB A p w ws * |val x| := by
  obtain ⟨p, hp, hW, hr⟩ := red_specM m hS ha fx hx
  obtain ⟨r1, r2⟩ := cellOf_rowOf true (p := p) (by have := hS.N ▸ hp; rwa [ha] at this)
  have hrow := hT.2 (rowOf true p) (by rw [ha]; exact r1)
  rw [ha, r2] at hrow
  have hlen : (rowWs cs (rowOf true p)).length = cs.length := by simp [rowWs]
  have hi : (cs.map (·.at (rowJ true (uM m x)))) = (rowWs cs (rowOf true p)).map SL.word := by
    unfold rowWs
    rw [List.map_map]
    refine List.map_congr_left fun c hc' => ?_
    have := List.all_eq_true.1 hT.1 c hc'
    simp only [Bool.and_eq_true, decide_eq_true_eq, ha] at this
    rw [col_at (by unfold nR; split_ifs <;> norm_num) this.1.1 this.1.2 this.2 (by rw [hr]; exact r1), hr]
    rfl
  generalize rowWs cs (rowOf true p) = ws at hrow hlen hi
  match ws, hlen, hrow, hi with
  | [], h, _, _ => simp at h; omega
  | w :: cw, hlen, hrow, hi =>
    have hws := hok _ _ _ hrow
    obtain ⟨⟨fw, hwb⟩, -, a1, a2⟩ := ws_spec hA hS.le hp hws hW
    have hS64 : A.S ≤ 64 := by
      simp only [wsOK, Bool.and_eq_true, decide_eq_true_eq] at hws; exact hws.1.1.1
    rw [ha] at a2
    simp only [F, ↓reduceIte] at a2
    exact ⟨p, w, cw, hlen, hrow, hi, hws, rowR_ge hS64 hW, fw, hwb, a1, a2⟩

/-! ## The starting values -/

/-- The values the operations start from in the mode `m`. -/
noncomputable def inputsM (m : Mode) (cs : List Col) (x : Binary64) : List Binary64 :=
  (cs.map (·.at (rowJ true (uM m x)))).reverse ++ [hi x 27, x]

/-- The kernel of `os` in the mode `m`. -/
noncomputable def kerM (m : Mode) (cs : List Col) (os : List SL.Op) (x : Binary64) : List Binary64 :=
  SL.runM m os (inputsM m cs x)

private theorem run8M (m : Mode) (w c0 : ℕ) (cs : List ℕ) (x xh : Binary64) (h : cs.length = 8) :
    let c := SL.word c0
    let xl := ExecFloat.Binary.sub x xh m
    let t := ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.mul xh xh m) (SL.word w) m)
      (ExecFloat.Binary.mul xl (ExecFloat.Binary.add x xh m) m) m
    let l := SL.runM m mid8n (startN (w :: c0 :: cs) t
      [ExecFloat.Binary.mul xl c m, ExecFloat.Binary.mul xh c m] x)
    let r := SL.runM m asinOps ((w :: c0 :: cs).reverse.map SL.word ++ [xh, x])
    r.getD 20 (SL.word 0) = ExecFloat.Binary.mul xh c m ∧ r.getD 0 (SL.word 0) = l.getD 0 (SL.word 0) := by
  match cs, h with
  | [_, _, _, _, _, _, _, _], _ =>
    simp only [asinOps, ops8n, mid8n, SL.runM, SL.Op.evalM, SL.Arg.get, startN, List.dropLast, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      and_self]

private theorem run8cM (m : Mode) (w c0 : ℕ) (cs : List ℕ) (x xh : Binary64) (h : cs.length = 8) :
    let c := SL.word c0
    let xl := ExecFloat.Binary.sub x xh m
    let t := ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.mul xh xh m) (SL.word w) m)
      (ExecFloat.Binary.mul xl (ExecFloat.Binary.add x xh m) m) m
    let l := SL.runM m mid8nc (startN (w :: c0 :: cs) t
      [ExecFloat.Binary.mul xl c m, ExecFloat.Binary.mul xh c m] x)
    let r := SL.runM m acosOps ((w :: c0 :: cs).reverse.map SL.word ++ [xh, x])
    r.getD 4 (SL.word 0) = l.getD 4 (SL.word 0) ∧ r.getD 0 (SL.word 0) = l.getD 0 (SL.word 0) := by
  match cs, h with
  | [_, _, _, _, _, _, _, _], _ =>
    simp only [acosOps, ops8nc, mid8nc, SL.runM, SL.Op.evalM, SL.Arg.get, startN, List.dropLast, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      and_self]

private theorem run4M (m : Mode) (w c0 : ℕ) (cs : List ℕ) (x xh : Binary64) (h : cs.length = 4) :
    (SL.runM m ops4n ((w :: c0 :: cs).reverse.map SL.word ++ [xh, x])).getD 0 (SL.word 0) =
      (SL.runM m mid4n (startN (w :: c0 :: cs) (ExecFloat.Binary.sub (ExecFloat.Binary.mul x x m)
        (SL.word w) m) [xh] x)).getD 0 (SL.word 0) := by
  match cs, h with
  | [_, _, _, _], _ =>
    simp only [ops4n, mid4n, SL.runM, SL.Op.evalM, SL.Arg.get, startN, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]

private theorem run4cM (m : Mode) (w c0 : ℕ) (cs : List ℕ) (x xh : Binary64) (h : cs.length = 4) :
    (SL.runM m ops4nc ((w :: c0 :: cs).reverse.map SL.word ++ [xh, x])).getD 0 (SL.word 0) =
      (SL.runM m mid4nc (startN (w :: c0 :: cs) (ExecFloat.Binary.sub (ExecFloat.Binary.mul x x m)
        (SL.word w) m) [xh] x)).getD 0 (SL.word 0) := by
  match cs, h with
  | [_, _, _, _], _ =>
    simp only [ops4nc, mid4nc, SL.runM, SL.Op.evalM, SL.Arg.get, startN, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]

/-- The ideals, as polynomials. -/
local macro "idealM " d:ident : tactic => `(tactic| (
  simp only [$d:ident, startN, startNI, SL.irunM, SL.runM, SL.Op.idealM, SL.Arg.ideal, SL.Op.evalM,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, pv]
  ring))

private theorem ideal8M (m : Mode) (w c0 : ℕ) (cs : List ℕ) (x t p pl : Binary64) (T Pl : ℝ)
    (h : cs.length = 8) :
    (SL.irunM m mid8n (startN (w :: c0 :: cs) t [pl, p] x)
      (startNI (w :: c0 :: cs) T [Pl, val p] (val x))).getD 0 0 =
      Pl + val x * (T * pv (cs.map fun c => val (SL.word c)) T) := by
  match cs, h with
  | [_, _, _, _, _, _, _, _], _ => idealM mid8n

private theorem ideal8cM (m : Mode) (w c0 : ℕ) (cs : List ℕ) (x t p pl : Binary64) (T Pl : ℝ)
    (h : cs.length = 8) :
    let Is := SL.irunM m mid8nc (startN (w :: c0 :: cs) t [pl, p] x)
      (startNI (w :: c0 :: cs) T [Pl, val p] (val x))
    let s := (SL.runM m mid8nc (startN (w :: c0 :: cs) t [pl, p] x)).getD 4 (SL.word 0)
    Is.getD 4 0 = val s ∧ val s + Is.getD 0 0 = val (SL.word 0x3ff921fb54442d18) +
      val (SL.word 0x3c91a62633145c07) -
        (val p + Pl + val x * (T * pv (cs.map fun c => val (SL.word c)) T)) := by
  match cs, h with
  | [_, _, _, _, _, _, _, _], _ =>
    refine ⟨rfl, ?_⟩
    idealM mid8nc

private theorem ideal4M (m : Mode) (w c0 : ℕ) (cs : List ℕ) (x t xh : Binary64) (T : ℝ)
    (h : cs.length = 4) :
    (SL.irunM m mid4n (startN (w :: c0 :: cs) t [xh] x)
      (startNI (w :: c0 :: cs) T [val xh] (val x))).getD 0 0 =
      val x * pv ((c0 :: cs).map fun c => val (SL.word c)) T := by
  match cs, h with
  | [_, _, _, _], _ => idealM mid4n

private theorem ideal4cM (m : Mode) (w c0 : ℕ) (cs : List ℕ) (x t xh : Binary64) (T : ℝ)
    (h : cs.length = 4) :
    (SL.irunM m mid4nc (startN (w :: c0 :: cs) t [xh] x)
      (startNI (w :: c0 :: cs) T [val xh] (val x))).getD 0 0 =
      val (SL.word 0x3ff921fb54442d18) - val x * pv ((c0 :: cs).map fun c => val (SL.word c)) T := by
  match cs, h with
  | [_, _, _, _], _ => idealM mid4nc

/-! ## What the kernels give -/

/-- What a kernel gives of `v`: `h + l` within `2/3·2^-54` of it, relatively, `l` small. -/
structure HL (v : ℝ) (h l : Binary64) : Prop where
  fh : Fin64 h
  fl : Fin64 l
  err : |val h + val l - v| ≤ 2 / 3 / 2 ^ 54 * |v|
  low : |val l| ≤ |v| / 48
  v0 : 1 / 2 ^ 900 ≤ |v|
  v1 : |v| ≤ 4

/-- `t_splitM` for a word of a table, as starting bounds. -/
theorem t8M (m : Mode) {w c0 : ℕ} {x : Binary64} (fx : Fin64 x) (h1 : |val x| ≤ 1)
    (h0 : 1 / 2 ^ 60 ≤ |val x|) (fw : Fin64 (SL.word w)) (hwb : |val (SL.word w)| ≤ 65536)
    (hn : numOK 256 c0 = true) (hc : c0OK c0 = true) {T : ℕ}
    (hT : |val x ^ 2 - val (SL.word w)| * 2 ^ 256 ≤ T) :
    let c := SL.word c0
    let xh := hi x 27
    let xl := ExecFloat.Binary.sub x xh m
    let t := ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.mul xh xh m) (SL.word w) m)
      (ExecFloat.Binary.mul xl (ExecFloat.Binary.add x xh m) m) m
    let p := ExecFloat.Binary.mul xh c m
    let pl := ExecFloat.Binary.mul xl c m
    (Fin64 t ∧ |val t - (val x ^ 2 - val (SL.word w))| * 2 ^ 256 ≤ eTsM T) ∧ Fin64 p ∧ Fin64 pl ∧
      (1 / 2 ≤ val c ∧ val c * 2 ^ 256 = num 256 c0) ∧
      |val p| ≤ val c * |val x| ∧ (1 - 1 / 2 ^ 25) * (val c * |val x|) ≤ |val p| ∧
      ∀ {b : SL.AV} {y : Binary64} {Y : ℝ}, b.Good |val x| y Y →
        SL.Goods |val x| (avPM (num 256 c0).toNat ++ [b]) ([pl, p] ++ [y])
          ([val x * val c - val p, val p] ++ [Y]) := by
  intro c xh xl t p pl
  obtain ⟨fc, vc⟩ := num_val hn
  simp only [c0OK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨c27, c1⟩, c2⟩ := hc
  have hw64 : c0 < 2 ^ 64 := by simp only [numOK, Bool.and_eq_true, decide_eq_true_eq] at hn; exact hn.1.1.1
  have hcb : ExecFloat.Binary.toNatBits (SL.word c0) = c0 := toNatBits_ofNatBits_lt _ hw64
  have hhi : hi (SL.word c0) 27 = SL.word c0 := by
    unfold NoFma.hi
    rw [hiWord_eq _ _ (by norm_num), hcb, c27, Nat.sub_zero]
  have hc0 : 1 / 2 ≤ val (SL.word c0) := by
    rw [vc, le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 255 ≤ (num 256 c0 : ℝ) := by exact_mod_cast c1
    calc (1 : ℝ) / 2 * 2 ^ 256 = 2 ^ 255 := by ring
      _ ≤ _ := this
  have hc2 : val (SL.word c0) ≤ 2 := by
    rw [vc, div_le_iff₀ (by positivity)]
    have : (num 256 c0 : ℝ) ≤ 2 ^ 257 := by exact_mod_cast c2
    calc (num 256 c0 : ℝ) ≤ 2 ^ 257 := this
      _ = 2 * 2 ^ 256 := by ring
  obtain ⟨⟨ft, et⟩, ⟨fp, bp⟩, ⟨fpl, bd, epl⟩⟩ := t_splitM m fx h1 h0 fw hwb fc hhi hc0 hc2
  change |val t - _| ≤ _ at et
  change Fin64 t at ft
  change Fin64 p at fp
  change |val p| ≤ _ at bp
  change |_ - val p| ≤ _ at bd
  change |val pl - (_ - val p)| ≤ _ at epl
  change Fin64 pl at fpl
  have hn0 : (0 : ℤ) ≤ num 256 c0 := le_trans (by positivity) c1
  set k := (num 256 c0).toNat with hk
  have hkr : (k : ℝ) = val c * 2 ^ 256 := by
    change (k : ℝ) = val (SL.word c0) * 2 ^ 256
    rw [vc, div_mul_cancel₀ _ (by positivity)]
    have : ((k : ℕ) : ℤ) = num 256 c0 := Int.toNat_of_nonneg hn0
    exact_mod_cast this
  have ha := abs_nonneg (val x)
  have hc00 : 0 ≤ val c := le_trans (by norm_num) hc0
  have hcx : 0 ≤ val c * |val x| := mul_nonneg hc00 ha
  have lp : (1 - 1 / 2 ^ 25) * (val c * |val x|) ≤ |val p| := by
    have e1 : |val x * val c| = val c * |val x| := by
      rw [abs_mul, abs_of_nonneg hc00, mul_comm]
    have := abs_sub_abs_le_abs_sub (val x * val c) (val p)
    rw [e1] at this
    linarith only [this, bd]
  have hkz : (k : ℝ) = (num 256 c0 : ℝ) := by
    have : ((k : ℕ) : ℤ) = num 256 c0 := Int.toNat_of_nonneg hn0
    exact_mod_cast this
  have cv : val (SL.word c0) * 2 ^ 256 = (num 256 c0 : ℝ) := hkr.symm.trans hkz
  refine ⟨⟨ft, ?_⟩, fp, fpl, ⟨hc0, cv⟩, bp, lp, ?_⟩
  · have k1 := mul_le_mul_of_nonneg_right et (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    have s := shr_ge (5 * T) 53
    unfold eTsM
    rw [Nat.cast_add]
    push_cast at s ⊢
    have h0T := abs_nonneg (val x ^ 2 - val (SL.word w))
    norm_num at k1 s hT ⊢
    linarith only [k1, s, hT, Nat.cast_nonneg (α := ℝ) T]
  · intro b y Y hb
    have S1 := SL.S_eq
    refine ⟨⟨fpl, ⟨?_, ?_, ?_, fun h => absurd h (by simp)⟩⟩, ⟨fp, ⟨?_, ?_, ?_,
      fun h => absurd h (by simp)⟩⟩, hb, trivial⟩
    · simp only [pow_one]
      rw [S1]
      have s := shr_ge k 25
      push_cast
      have k1 := mul_le_mul_of_nonneg_right bd (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      have k2 := mul_le_mul_of_nonneg_right
        (show (k : ℝ) / 2 ^ 25 ≤ ((k >>> 25 : ℕ) : ℝ) + 1 by linarith only [s]) ha
      refine le_trans k1 (le_trans (le_of_eq (by rw [hkr]; ring)) k2)
    · simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le
    · simp only [pow_one]
      rw [S1]
      have s := shr_ge k 76
      push_cast
      have k1 := mul_le_mul_of_nonneg_right epl (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      have k2 := mul_le_mul_of_nonneg_right
        (show (k : ℝ) / 2 ^ 76 ≤ ((k >>> 76 : ℕ) : ℝ) + 1 by linarith only [s]) ha
      refine le_trans k1 (le_trans (le_of_eq (by rw [hkr]; ring)) k2)
    · simp only [pow_one]; rw [S1, hkr]
      have := mul_le_mul_of_nonneg_right bp (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      refine this.trans (le_of_eq (by ring))
    · simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le
    · simp only [pow_one, Nat.cast_zero, zero_mul, sub_self, abs_zero]; exact le_rfl

private theorem abs_le_arcsin' {x : ℝ} (h : |x| ≤ 1) : |x| ≤ |Real.arcsin x| ∧ |Real.arcsin x| ≤ 4 := by
  refine ⟨abs_le_arcsin h, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith only [Real.neg_pi_div_two_le_arcsin x, Real.pi_le_four]
  · linarith only [Real.arcsin_le_pi_div_two x, Real.pi_le_four]

/-- `xh`, among the starting values of the loose kernels. -/
private theorem zH4 {x : Binary64} (fx : Fin64 x) (hx0 : 1 / 2 ^ 60 ≤ |val x|)
    {b : SL.AV} {y : Binary64} {Y : ℝ} (hb : b.Good |val x| y Y) :
    SL.Goods |val x| ([avH 0] ++ [b]) ([hi x 27] ++ [y]) ([val (hi x 27)] ++ [Y]) := by
  obtain ⟨fh, -, -, -, hh⟩ := hi_spec fx (.inr (by
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)).trans ?_
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact hx0)) 27 ⟨by norm_num, by norm_num⟩
  refine ⟨⟨fh, ⟨?_, ?_, ?_, fun h => absurd h (by simp [avH])⟩⟩, hb, trivial⟩
  · simp only [avH, pow_one, Nat.add_zero]
    rw [SL.S_eq]; push_cast
    have := mul_le_mul_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    exact this.trans (le_of_eq (by ring))
  · simp only [avH, Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le
  · simp [avH]

/-- **`asin`, the tight kernel.** -/
theorem ker8M (m : Mode) {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {D : ℕ} (hD : 2 ^ 55 ≤ D) {cs : List Col} (hl : cs.length = 10)
    (hT : TabOKc A (rowOK8M A D) cs) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 60 ≤ |val x|)
    (h1 : |val x| ≤ 1) (hx : val x ^ 2 ≤ xMax true) :
    HL (Real.arcsin (val x)) ((kerM m cs asinOps x).getD 20 (SL.word 0))
      ((kerM m cs asinOps x).getD 0 (SL.word 0)) := by
  obtain ⟨p, w, ws, hlen, hrow, hi', hws, -, fw, hwb, a1, a2⟩ := row_factsM m hS ha hA hT
    (fun p w ws h => by
      match ws, h with
      | c0 :: cs, h => simp only [rowOK8M, Bool.and_eq_true] at h; exact h.1.1) (by omega) fx hx
  match ws, hlen, hrow, a2, hws with
  | [], h, _, _, _ => simp at h; omega
  | c0 :: cs', hlen, hrow, a2, hws =>
  have hl8 : cs'.length = 8 := by simp at hlen; omega
  simp only [rowOK8M, Poly.forceN_eq, Bool.and_eq_true] at hrow
  obtain ⟨⟨-, hc⟩, hrow⟩ := hrow
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i Y rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨hp1, hE⟩, hm⟩ := hrow
  have hn : numOK 256 c0 = true := by
    simp only [wsOK, Bool.and_eq_true, List.all_cons] at hws
    exact hws.2.1
  obtain ⟨⟨ft, et⟩, fp, -, ⟨c0h, cv⟩, -, lp, hz⟩ := t8M m fx h1 h0 fw hwb hn hc a1
  have G := runNM_good m hrun fx ft h1 h0 (by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    rw [one_mul] at this
    exact this.trans_eq (by norm_num)) a1 et hz
  obtain ⟨fy, H⟩ := goods_at G (i := 0) rfl
  rw [ideal8M _ _ _ _ _ _ _ _ _ _ hl8] at H
  have e1 := H.e
  have m1 := H.m
  rw [hp1, pow_one, SL.S_eq] at e1 m1
  obtain ⟨r1, r2⟩ := run8M m w c0 cs' x (hi x 27) hl8
  have hk : kerM m cs asinOps x =
      SL.runM m asinOps ((w :: c0 :: cs').reverse.map SL.word ++ [hi x 27, x]) := by
    unfold kerM inputsM; rw [hi', ← List.map_reverse]
  rw [hk, r1, r2]
  have p0 := abs_nonneg (val x)
  set c := val (SL.word c0)
  set yp := ExecFloat.Binary.mul (hi x 27) (SL.word c0) m
  set yl := (SL.runM m mid8n (startN (w :: c0 :: cs') _ _ x)).getD 0 (SL.word 0)
  set I := val x * c - val yp + val x * ((val x ^ 2 - val (SL.word w)) *
    pv (cs'.map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w)))
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = rowB A p w (c0 :: cs') := ⟨_, rfl⟩
  rw [← hB] at a2 hE
  have hvc : val x * pv ((c0 :: cs').map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w)) =
      val yp + I := by
    simp only [I, c, List.map_cons, pv]; ring
  rw [hvc] at a2
  have hE' : ((Y.e : ℝ) + B) * D ≤ c * 2 ^ 256 := by
    rw [cv]; exact_mod_cast hE
  have hm' : ((Y.m : ℝ) + Y.e) * 64 ≤ c * 2 ^ 256 := by
    rw [cv]; exact_mod_cast hm
  have hD' : (2 : ℝ) ^ 55 ≤ D := by exact_mod_cast hD
  have hc0 : (0 : ℝ) ≤ c := le_trans (by norm_num) c0h
  set v := Real.arcsin (val x) with hv
  -- the error of `p + f`
  have t1 := abs_add_le (val yl - I) (val yp + I - v)
  rw [show val yl - I + (val yp + I - v) = val yp + val yl - v by ring] at t1
  have t1' := mul_le_mul_of_nonneg_right t1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have k1 : |val yp + val yl - v| * 2 ^ 256 ≤ (Y.e + B) * |val x| := by
    linarith only [t1', e1, a2]
  have k2 : |val yp + val yl - v| * 2 ^ 55 ≤ c * |val x| := by
    have q1 := mul_le_mul_of_nonneg_right k1 (by positivity : (0 : ℝ) ≤ D)
    have q2 := mul_le_mul_of_nonneg_right hE' p0
    have q3 := mul_le_mul_of_nonneg_left hD'
      (mul_nonneg (abs_nonneg (val yp + val yl - v)) (by positivity : (0 : ℝ) ≤ 2 ^ 256))
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    linarith only [q1, q2, q3]
  have k3 : |val yl| ≤ c * |val x| / 64 := by
    have ht := abs_sub_abs_le_abs_sub (val yl) I
    have m2 := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    have q2 := mul_le_mul_of_nonneg_right hm' p0
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    linarith only [m1, m2, e1, q2]
  have hcx : 0 ≤ c * |val x| := mul_nonneg hc0 p0
  have vlow : c * |val x| * (98 / 100) ≤ |v| := by
    have s1 := abs_sub_abs_le_abs_sub (val yp) (-val yl)
    rw [abs_neg, sub_neg_eq_add] at s1
    have s2 := abs_sub_abs_le_abs_sub (val yp + val yl) v
    linarith only [s1, s2, lp, k2, k3, hcx]
  have av := abs_le_arcsin' h1
  refine ⟨fp, fy, ?_, ?_, ?_, av.2⟩
  · linarith only [k2, vlow, hcx]
  · linarith only [k3, vlow, hcx]
  · exact le_trans (le_trans (by norm_num) h0) av.1

/-- **`acos`, the tight kernel.** -/
theorem ker8cM (m : Mode) {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {D : ℕ} (hD : 3 * 2 ^ 53 ≤ D) {cs : List Col} (hl : cs.length = 10)
    (hT : TabOKc A (rowOK8cM A D) cs) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 60 ≤ |val x|)
    (h1 : |val x| ≤ 1) (hx : val x ^ 2 ≤ xMax true) (hf : 1 / 2 ^ 8 ≤ Real.arccos (val x)) :
    HL (Real.arccos (val x)) ((kerM m cs acosOps x).getD 4 (SL.word 0))
      ((kerM m cs acosOps x).getD 0 (SL.word 0)) := by
  obtain ⟨p, w, ws, hlen, hrow, hi', hws, hR, fw, hwb, a1, a2⟩ := row_factsM m hS ha hA hT
    (fun p w ws h => by
      match ws, h with
      | c0 :: cs, h => simp only [rowOK8cM, Bool.and_eq_true] at h; exact h.1.1) (by omega) fx hx
  match ws, hlen, hrow, a2, hws with
  | [], h, _, _, _ => simp at h; omega
  | c0 :: cs', hlen, hrow, a2, hws =>
  have hl8 : cs'.length = 8 := by simp at hlen; omega
  simp only [rowOK8cM, Poly.forceN_eq, Bool.and_eq_true] at hrow
  obtain ⟨⟨-, hc⟩, hrow⟩ := hrow
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i L r1 r2 r3 s rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨hpL, hps⟩, hm⟩, hE⟩ := hrow
  have hn : numOK 256 c0 = true := by
    simp only [wsOK, Bool.and_eq_true, List.all_cons] at hws
    exact hws.2.1
  obtain ⟨⟨ft, et⟩, -, -, ⟨-, -⟩, -, -, hz⟩ := t8M m fx h1 h0 fw hwb hn hc a1
  have G := runNM_good m hrun fx ft h1 h0 hR a1 et hz
  obtain ⟨fy, H⟩ := goods_at G (i := 0) rfl
  obtain ⟨fs, Hs⟩ := goods_at G (i := 4) rfl
  obtain ⟨i1, i2⟩ := ideal8cM m w c0 cs' x
    (ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.mul (hi x 27) (hi x 27) m)
      (SL.word w) m) (ExecFloat.Binary.mul (ExecFloat.Binary.sub x (hi x 27) m)
      (ExecFloat.Binary.add x (hi x 27) m) m) m)
    (ExecFloat.Binary.mul (hi x 27) (SL.word c0) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.sub x (hi x 27) m) (SL.word c0) m)
    (val x ^ 2 - val (SL.word w))
    (val x * val (SL.word c0) - val (ExecFloat.Binary.mul (hi x 27) (SL.word c0) m)) hl8
  have e1 := H.e
  have m1 := H.m
  rw [hpL, pow_zero, mul_one, SL.S_eq] at e1 m1
  have l1 := Hs.l
  rw [hps, pow_zero, mul_one, SL.S_eq, i1] at l1
  obtain ⟨u1, u2⟩ := run8cM m w c0 cs' x (hi x 27) hl8
  have hk : kerM m cs acosOps x =
      SL.runM m acosOps ((w :: c0 :: cs').reverse.map SL.word ++ [hi x 27, x]) := by
    unfold kerM inputsM; rw [hi', ← List.map_reverse]
  rw [hk, u1, u2]
  set yp := ExecFloat.Binary.mul (hi x 27) (SL.word c0) m
  generalize startN (w :: c0 :: cs') _ _ x = start at fs l1 i1 i2 e1 m1 fy ⊢
  set sv := (SL.runM m mid8nc start).getD 4 (SL.word 0)
  set yl := (SL.runM m mid8nc start).getD 0 (SL.word 0)
  set I := (SL.irunM m mid8nc start _).getD 0 0 with hI
  set P := val x * pv ((c0 :: cs').map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w)) with hP
  have hP' : val yp + (val x * val (SL.word c0) - val yp) +
      val x * ((val x ^ 2 - val (SL.word w)) *
        pv (cs'.map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w))) = P := by
    simp only [hP, List.map_cons, pv]; ring
  rw [hP'] at i2
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = rowB A p w (c0 :: cs') := ⟨_, rfl⟩
  rw [← hB] at a2 hE
  have a3 : |P - Real.arcsin (val x)| * 2 ^ 256 ≤ B :=
    a2.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h1)
  have hE' : ((L.e : ℝ) + B + 2 ^ 166) * D + (L.e + B + 2 ^ 166) + L.m + L.e ≤ s.l := by
    exact_mod_cast hE
  have hm' : ((L.m : ℝ) + L.e) * 64 ≤ s.l := by exact_mod_cast hm
  have hD' : (3 * 2 ^ 53 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨-, -, -, c4⟩ := c_spec
  have hfe := Real.arccos_eq_pi_div_two_sub_arcsin (val x)
  set f := Real.arccos (val x)
  set C := val (SL.word 0x3ff921fb54442d18) + val (SL.word 0x3c91a62633145c07)
  have t0 : |C - P - f| ≤ |C - Real.pi / 2| + |P - Real.arcsin (val x)| := by
    rw [show C - P - f = (C - Real.pi / 2) - (P - Real.arcsin (val x)) by rw [hfe]; ring]
    exact abs_sub _ _
  have c5 : |C - Real.pi / 2| * 2 ^ 256 ≤ 2 ^ 166 := by
    refine (mul_le_mul_of_nonneg_right c4 (by positivity : (0 : ℝ) ≤ 2 ^ 256)).trans (le_of_eq ?_)
    norm_num
  have t1 := abs_add_le (val yl - I) (C - P - f)
  rw [show val yl - I + (C - P - f) = val sv + val yl - f by rw [← i2]; ring] at t1
  have t0' := mul_le_mul_of_nonneg_right t0 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have t1' := mul_le_mul_of_nonneg_right t1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  set E : ℝ := L.e + B + 2 ^ 166 with hEd
  have k1 : |val sv + val yl - f| * 2 ^ 256 ≤ E := by linarith only [t0', t1', e1, a3, c5]
  have k3 : |val yl| * 2 ^ 256 ≤ L.m + L.e := by
    have ht := abs_sub_abs_le_abs_sub (val yl) I
    have m2 := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    linarith only [m1, m2, e1]
  have vlow : E * D ≤ |f| * 2 ^ 256 := by
    have s1 := abs_sub_abs_le_abs_sub (val sv) (-val yl)
    rw [abs_neg, sub_neg_eq_add] at s1
    have s2 := abs_sub_abs_le_abs_sub (val sv + val yl) f
    have s1' := mul_le_mul_of_nonneg_right s1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    have s2' := mul_le_mul_of_nonneg_right s2 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    linarith only [s1', s2', l1, k1, k3, hE']
  have f0 : 0 ≤ f := Real.arccos_nonneg _
  have f4 : |f| ≤ 4 := by
    rw [abs_of_nonneg f0]; exact (Real.arccos_le_pi _).trans Real.pi_le_four
  have E0 : 0 ≤ E := le_trans (mul_nonneg (abs_nonneg _) (by positivity)) k1
  have k2 : |val sv + val yl - f| * (3 * 2 ^ 53) ≤ |f| := by
    have q1 := mul_le_mul_of_nonneg_right k1 (by positivity : (0 : ℝ) ≤ 3 * 2 ^ 53)
    have q2 := mul_le_mul_of_nonneg_left hD' E0
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    linarith only [q1, q2, vlow]
  refine ⟨fs, fy, ?_, ?_, ?_, f4⟩
  · linarith only [k2]
  · -- `f` is small beside `s`
    have s1 := abs_sub_abs_le_abs_sub (val sv) (-val yl)
    rw [abs_neg, sub_neg_eq_add] at s1
    have s2 := abs_sub_abs_le_abs_sub (val sv + val yl) f
    have h64 : |val yl| * 64 ≤ |val sv| := by
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
      linarith only [k3, hm', l1]
    have s3 := abs_sub_abs_le_abs_sub (val sv) (-val yl)
    rw [abs_neg, sub_neg_eq_add] at s3
    linarith only [s2, s3, h64, k2, abs_nonneg f, abs_nonneg (val yl)]
  · rw [abs_of_nonneg f0]; exact le_trans (by norm_num) hf

/-- **`asin`, the loose kernel.** -/
theorem ker4M (m : Mode) {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {D : ℕ} {cs : List Col} (hl : cs.length = 6) (hT : TabOKc A (rowOK4M A D) cs) {x : Binary64}
    (fx : Fin64 x) (h0 : 1 / 2 ^ 60 ≤ |val x|) (h1 : |val x| ≤ 1) (hx : val x ^ 2 ≤ xMax true) :
    Fin64 ((kerM m cs ops4n x).getD 0 (SL.word 0)) ∧
      |val ((kerM m cs ops4n x).getD 0 (SL.word 0)) - Real.arcsin (val x)| * D ≤
        |Real.arcsin (val x)| := by
  obtain ⟨p, w, ws, hlen, hrow, hi', hws, hR, fw, hwb, a1, a2⟩ := row_factsM m hS ha hA hT
    (fun p w ws h => by simp only [rowOK4M, Bool.and_eq_true] at h; exact h.1) (by omega) fx hx
  match ws, hlen, hrow, a2, hws with
  | [], h, _, _, _ => simp at h; omega
  | c0 :: cs', hlen, hrow, a2, hws =>
  have hl4 : cs'.length = 4 := by simp at hlen; omega
  obtain ⟨ft, et0⟩ := t_plainM m fx (by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1) fw hwb
  have et : |val (ExecFloat.Binary.sub (ExecFloat.Binary.mul x x m) (SL.word w) m) -
      (val x ^ 2 - val (SL.word w))| * 2 ^ 256 ≤ eTM (tM A p (num 64 w)) w := by
    have hw' : numOK 64 w = true := by
      simp only [wsOK, Bool.and_eq_true] at hws; exact hws.1.1.2
    obtain ⟨-, vw⟩ := num_val hw'
    have hn : |val (SL.word w)| * 2 ^ 64 = ((num 64 w).natAbs : ℝ) := by
      rw [vw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_mul_cancel₀ _ (by positivity),
        ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hs := shr_ge ((num 64 w).natAbs * 2 ^ 192 + 5 * tM A p (num 64 w)) 52
    have hx2 : val x ^ 2 ≤ |val x ^ 2 - val (SL.word w)| + |val (SL.word w)| := by
      have := abs_add_le (val x ^ 2 - val (SL.word w)) (val (SL.word w))
      rw [sub_add_cancel, abs_of_nonneg (sq_nonneg _)] at this; exact this
    unfold eTM
    rw [Nat.cast_add]
    generalize tM A p (num 64 w) = T at a1 hs ⊢
    push_cast at hs ⊢
    have k := mul_le_mul_of_nonneg_right et0 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    norm_num at k hs a1 hn ⊢
    linarith only [k, hs, a1, hn, hx2, Nat.cast_nonneg (α := ℝ) T]
  simp only [rowOK4M, Poly.forceN_eq, Bool.and_eq_true] at hrow
  obtain ⟨-, hrow⟩ := hrow
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i y rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hp, hE⟩ := hrow
  have G := runNM_good m hrun fx ft h1 h0 (by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    rw [one_mul] at this
    exact this.trans_eq (by norm_num)) a1 et (zH4 fx h0)
  obtain ⟨fy, H⟩ := goods_at G (i := 0) rfl
  rw [ideal4M _ _ _ _ _ _ _ _ hl4] at H
  have e1 := H.e
  have l1 := H.l
  rw [hp, pow_one, SL.S_eq] at e1 l1
  have hk : kerM m cs ops4n x =
      SL.runM m ops4n ((w :: c0 :: cs').reverse.map SL.word ++ [hi x 27, x]) := by
    unfold kerM inputsM; rw [hi', ← List.map_reverse]
  rw [hk, run4M _ _ _ _ _ _ hl4]
  refine ⟨fy, ?_⟩
  set yv := (SL.runM m mid4n (startN (w :: c0 :: cs') _ [hi x 27] x)).getD 0 (SL.word 0)
  set Y := val x * pv ((c0 :: cs').map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w))
  set ρ := |val x| with hρ
  have hρ0 : 0 ≤ ρ := abs_nonneg _
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = rowB A p w (c0 :: cs') := ⟨_, rfl⟩
  rw [← hB] at a2 hE
  have hE' : ((y.e : ℝ) + B) * (D + 1) ≤ y.l := by exact_mod_cast hE
  have h3 := mul_le_mul_of_nonneg_right hE' hρ0
  set f := Real.arcsin (val x)
  have t1 := abs_add_le (val yv - Y) (Y - f)
  rw [sub_add_sub_cancel] at t1
  have t2 := abs_add_le f (Y - f)
  rw [add_sub_cancel] at t2
  have t1' := mul_le_mul_of_nonneg_right t1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have t2' := mul_le_mul_of_nonneg_right t2 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have k1 : |val yv - f| * 2 ^ 256 ≤ (y.e + B) * ρ := by linarith only [t1', e1, a2]
  have k2 := mul_le_mul_of_nonneg_right k1 hD0
  have k3 : 0 ≤ (y.e : ℝ) * ρ := by positivity
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
  linarith only [k2, h3, t2', l1, a2, k3]

/-- **`acos`, the loose kernel.** -/
theorem ker4cM (m : Mode) {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {D : ℕ} {cs : List Col} (hl : cs.length = 6) (hT : TabOKc A (rowOK4cM A D) cs) {x : Binary64}
    (fx : Fin64 x) (h0 : 1 / 2 ^ 60 ≤ |val x|) (h1 : |val x| ≤ 1) (hx : val x ^ 2 ≤ xMax true) :
    Fin64 ((kerM m cs ops4nc x).getD 0 (SL.word 0)) ∧
      |val ((kerM m cs ops4nc x).getD 0 (SL.word 0)) - Real.arccos (val x)| * D ≤
        |Real.arccos (val x)| := by
  obtain ⟨p, w, ws, hlen, hrow, hi', hws, hR, fw, hwb, a1, a2⟩ := row_factsM m hS ha hA hT
    (fun p w ws h => by simp only [rowOK4cM, Bool.and_eq_true] at h; exact h.1) (by omega) fx hx
  match ws, hlen, hrow, a2, hws with
  | [], h, _, _, _ => simp at h; omega
  | c0 :: cs', hlen, hrow, a2, hws =>
  have hl4 : cs'.length = 4 := by simp at hlen; omega
  obtain ⟨ft, et0⟩ := t_plainM m fx (by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1) fw hwb
  have et : |val (ExecFloat.Binary.sub (ExecFloat.Binary.mul x x m) (SL.word w) m) -
      (val x ^ 2 - val (SL.word w))| * 2 ^ 256 ≤ eTM (tM A p (num 64 w)) w := by
    have hw' : numOK 64 w = true := by
      simp only [wsOK, Bool.and_eq_true] at hws; exact hws.1.1.2
    obtain ⟨-, vw⟩ := num_val hw'
    have hn : |val (SL.word w)| * 2 ^ 64 = ((num 64 w).natAbs : ℝ) := by
      rw [vw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_mul_cancel₀ _ (by positivity),
        ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hs := shr_ge ((num 64 w).natAbs * 2 ^ 192 + 5 * tM A p (num 64 w)) 52
    have hx2 : val x ^ 2 ≤ |val x ^ 2 - val (SL.word w)| + |val (SL.word w)| := by
      have := abs_add_le (val x ^ 2 - val (SL.word w)) (val (SL.word w))
      rw [sub_add_cancel, abs_of_nonneg (sq_nonneg _)] at this; exact this
    unfold eTM
    rw [Nat.cast_add]
    generalize tM A p (num 64 w) = T at a1 hs ⊢
    push_cast at hs ⊢
    have k := mul_le_mul_of_nonneg_right et0 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    norm_num at k hs a1 hn ⊢
    linarith only [k, hs, a1, hn, hx2, Nat.cast_nonneg (α := ℝ) T]
  simp only [rowOK4cM, Poly.forceN_eq, Bool.and_eq_true] at hrow
  obtain ⟨-, hrow⟩ := hrow
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i y rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hp, hE⟩ := hrow
  have G := runNM_good m hrun fx ft h1 h0 hR a1 et (zH4 fx h0)
  obtain ⟨fy, H⟩ := goods_at G (i := 0) rfl
  rw [ideal4cM _ _ _ _ _ _ _ _ hl4] at H
  have e1 := H.e
  have l1 := H.l
  rw [hp, pow_zero, mul_one, SL.S_eq] at e1 l1
  have hk : kerM m cs ops4nc x =
      SL.runM m ops4nc ((w :: c0 :: cs').reverse.map SL.word ++ [hi x 27, x]) := by
    unfold kerM inputsM; rw [hi', ← List.map_reverse]
  rw [hk, run4cM _ _ _ _ _ _ hl4]
  refine ⟨fy, ?_⟩
  set yv := (SL.runM m mid4nc (startN (w :: c0 :: cs') _ [hi x 27] x)).getD 0 (SL.word 0)
  set P := val x * pv ((c0 :: cs').map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w))
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = rowB A p w (c0 :: cs') := ⟨_, rfl⟩
  rw [← hB] at a2 hE
  have a3 : |P - Real.arcsin (val x)| * 2 ^ 256 ≤ B :=
    a2.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h1)
  have hE' : ((y.e : ℝ) + B + 2 ^ 203) * (D + 1) ≤ y.l := by exact_mod_cast hE
  obtain ⟨-, -, c4, -⟩ := c_spec
  have hfe := Real.arccos_eq_pi_div_two_sub_arcsin (val x)
  set f := Real.arccos (val x)
  set C := val (SL.word 0x3ff921fb54442d18)
  have t0 : |C - P - f| ≤ |C - Real.pi / 2| + |P - Real.arcsin (val x)| := by
    rw [show C - P - f = (C - Real.pi / 2) - (P - Real.arcsin (val x)) by rw [hfe]; ring]; exact abs_sub _ _
  have t1 := abs_add_le (val yv - (C - P)) (C - P - f)
  rw [sub_add_sub_cancel] at t1
  have t2 := abs_add_le f (C - P - f)
  rw [add_sub_cancel] at t2
  have t0' := mul_le_mul_of_nonneg_right t0 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have t1' := mul_le_mul_of_nonneg_right t1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have t2' := mul_le_mul_of_nonneg_right t2 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have c5 : |C - Real.pi / 2| * 2 ^ 256 ≤ 2 ^ 203 := by
    refine (mul_le_mul_of_nonneg_right c4 (by positivity : (0 : ℝ) ≤ 2 ^ 256)).trans (le_of_eq ?_); norm_num
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have k1 : |val yv - f| * 2 ^ 256 ≤ y.e + B + 2 ^ 203 := by linarith only [t0', t1', e1, a3, c5]
  have k2 := mul_le_mul_of_nonneg_right k1 hD0
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
  linarith only [k2, hE', t2', t0', l1, a3, c5, Nat.cast_nonneg (α := ℝ) y.e]

end Mathri.Atan.F64.AnyMode.NoFma.Pn
