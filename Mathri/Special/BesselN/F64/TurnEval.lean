/-
The value of `turnE`: `turn_eval`, the parts of `TurnVal`.
-/
module

public import Mathri.Special.BesselN.F64.TurnVal
public import Mathri.Special.BesselN.F64.TurnFn
import Mathri.Special.BesselJ.F64.IRKit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.BesselN Mathri.Special.BesselJ.F64
open Mathri.IR.SL (word Ctx)
open Mathri.Special.Expint.F64 (nm)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-! ## The words of the tables -/

private theorem ldV_row (L : Ld) (h0 : L.o = 0) {i : BitVec 32} {k : ℕ} (hT : L.T.length < 2 ^ 32) (h : i.toNat * 2 ^ L.s + k < L.T.length) :
    ldV L i k = word (L.T.getD (i.toNat * 2 ^ L.s + k) 0).toNat := by
  have e : ((i <<< L.s) + BitVec.ofNat 32 k).toNat = i.toNat * 2 ^ L.s + k := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : i.toNat * 2 ^ L.s < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ldV, ite_eq_left h0, e, Nat.mod_eq_of_lt h]

private theorem row_words (T : List (BitVec 64)) {o K : ℕ} (h : o + K ≤ T.length) :
    (List.range K).map (fun k => word (T.getD (o + k) 0).toNat) = (((T.drop o).take K).map BitVec.toNat).map dw := by
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  have hj : j < K := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem _ _ (by omega)]

private theorem ld1 (L : Ld) (h0 : L.o = 0) {i : BitVec 32} {K : ℕ} (hk : L.ks = List.range K) (hT : L.T.length < 2 ^ 32) (h : i.toNat * 2 ^ L.s + K ≤ L.T.length) :
    ldW [L] i = (((L.T.drop (i.toNat * 2 ^ L.s)).take K).map BitVec.toNat).map dw := by
  rw [ldW, List.map_singleton, List.flatten_singleton, hk, ← row_words _ h]
  exact List.map_congr_left fun k hk => ldV_row L h0 hT (by have := List.mem_range.1 hk; omega)

private theorem len_zm : ProgData.Zm.length = 256 := by decide +kernel
private theorem len_ab : ProgData.TurnAB.length = 256 := by decide +kernel
private theorem len_air : ProgData.Airy.length = 1024 := by decide +kernel
private theorem len_cb : F32.TrnData.CB.length = 256 := by decide +kernel

private theorem zm_ld {i : BitVec 32} (h : i.toNat < 8) : ldW [zmLd] i = (zmRow i.toNat 0).map dw ++ (zmRow i.toNat 16).map dw := by
  rw [ld1 zmLd rfl (K := 32) rfl (by rw [show zmLd.T = ProgData.Zm from rfl, len_zm]; norm_num) (by rw [show zmLd.T = ProgData.Zm from rfl, len_zm, show zmLd.s = 5 from rfl]; omega)]
  rw [zmRow, zmRow, ← List.map_append, ← List.map_append, show zmLd.T = ProgData.Zm from rfl, show zmLd.s = 5 from rfl, show i.toNat * 2 ^ 5 = 32 * i.toNat by omega,
    show ∀ l : List (BitVec 64), l.take 32 = l.take 16 ++ (l.drop 16).take 16 from fun l => List.take_add (i := 16) (j := 16), List.drop_drop]; rfl

private theorem ab_ld {i : BitVec 32} (h : i.toNat < 2) : ldW [abLd] i = (abRow i.toNat 0 104).map dw := by
  rw [ld1 abLd rfl (K := 104) rfl (by rw [show abLd.T = ProgData.TurnAB from rfl, len_ab]; norm_num) (by rw [show abLd.T = ProgData.TurnAB from rfl, len_ab, show abLd.s = 7 from rfl]; omega),
    show abLd.T = ProgData.TurnAB from rfl, show abLd.s = 7 from rfl, show i.toNat * 2 ^ 7 = 128 * i.toNat + 0 by omega]; rfl

private theorem air_ld {i : BitVec 32} (h : i.toNat < 63) : ldW [airyLd] i = (airRow i.toNat).map dw := by
  rw [ld1 airyLd rfl (K := 16) rfl (by rw [show airyLd.T = ProgData.Airy from rfl, len_air]; norm_num) (by rw [show airyLd.T = ProgData.Airy from rfl, len_air, show airyLd.s = 4 from rfl]; omega),
    show airyLd.T = ProgData.Airy from rfl, show airyLd.s = 4 from rfl, show i.toNat * 2 ^ 4 = 16 * i.toNat by omega]; rfl

private theorem cb_ld (i : BitVec 32) : ldW [cbLd] i = [word (cbW i.toNat 0), word (cbW i.toNat 1)] := by
  have e : ∀ k < 2, ldV cbLd i k = word (cbW i.toNat k) := fun k hk => by
    have : ((i <<< 1) + BitVec.ofNat 32 k).toNat % 256 = 2 * (i.toNat % 128) + k := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    rw [ldV, ite_eq_left (show cbLd.o = 0 from rfl), show cbLd.T = F32.TrnData.CB from rfl, len_cb, show cbLd.s = 1 from rfl, this, cbW]
  show [ldV cbLd i 0, ldV cbLd i 1] = _
  rw [e 0 (by norm_num), e 1 (by norm_num)]

/-! ## The kernels -/

private theorem sq_ker (b : Bool) : kerOk 2 [] (fun a _ => sqK b a) = true := by cases b <;> decide +kernel
private theorem zm_ker (b : Bool) : kerOk 1 [zmLd] (zmK b) = true := by cases b <;> decide +kernel
private theorem cb_ker (b : Bool) : kerOk 1 [cbLd] (cbK b) = true := by cases b <;> decide +kernel
private theorem t_ker (b : Bool) : kerOk 9 [] (fun a _ => tK b a) = true := by cases b <;> decide +kernel
private theorem ab_ker (b : Bool) : kerOk 3 [abLd] (abK b) = true := by cases b <;> decide +kernel
private theorem air_ker (b : Bool) : kerOk 1 [airyLd] (airyK b) = true := by cases b <;> decide +kernel
private theorem out_ker (b : Bool) : kerOk 9 [] (fun a _ => outK b a) = true := by cases b <;> decide +kernel

private theorem sq_ev (b : Bool) {ρ : Env (Ctx [] 2)} {m x : Binary64} (h : SL.vals 2 ρ = [m, x].reverse) :
    (kerP 2 4 (sqK b)).evalP rw32 ρ = tupD 4 [(sqS b m x).1, (sqS b m x).2, sqP b (tnZ b m x), sqC b (tnZ b m x)] := by
  obtain ⟨r, hr, e⟩ := kerP_eval (sq_ker b) (as := [m, x]) rfl h (P := fun r => r = [(sqS b m x).1, (sqS b m x).2, sqP b (tnZ b m x), sqC b (tnZ b m x)]) fun g h1 => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, at_v, show List.range 2 = [0, 1] from rfl] at h1
    have k := sqK_w b g 0 1
    rw [h1.1, h1.2] at k; exact k
  rw [e, hr]

private instance (b : Bool) (s : String) (cs : List Va) (z : Va) : Grow (zmP b s cs z) := by unfold zmP; infer_instance

private theorem zmP_w (b : Bool) (s : String) (g : ℕ → Binary64) (cs : List Va) (z : Va) :
    Wp g (zmP b s cs z) fun r => r.at g = zmD b (cs.map (Va.at g)) (z.at g) := by
  unfold zmP
  refine (hor_w _ _ _).bind fun p hp => (ma_w _ _ _ _ _).bind fun q hq => (fast_w _ _ _).mono fun r hr => ?_
  rw [hr, hq, hp, zmD, List.map_drop, List.getD_map, List.getD_map]

private theorem zm_ev (b : Bool) {ρ : Env (Ctx [.u32] 1)} {z : Binary64} {i : BitVec 32} (hi : ixV 1 ρ = i) (h8 : i.toNat < 8) (h : SL.vals 1 ρ = [z].reverse) :
    let H := fun o => zmD b ((zmRow i.toNat o).map dw) z
    (kerE 1 4 [zmLd] (zmK b)).evalP rw32 ρ = tupD 4 [(H 0).1, (H 0).2, (H 16).1, (H 16).2] := by
  intro H
  obtain ⟨r, hr, e⟩ := kerE_eval (k := 4) (zm_ker b) rfl (as := [z]) rfl h (P := fun r => r = [(H 0).1, (H 0).2, (H 16).1, (H 16).2]) fun g ts h1 h2 => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, at_v, show List.range 1 = [0] from rfl] at h1
    rw [hi, zm_ld h8] at h2
    have l : ((zmRow i.toNat 0).map dw).length = 16 := by
      rw [List.length_map, zmRow, List.length_map, List.length_take, List.length_drop, len_zm]; omega
    show Wp g (zmK b [.v 0] ts) _
    unfold zmK
    refine (zmP_w _ _ _ _ _).bind fun p hp => (zmP_w _ _ _ _ _).bind fun q hq => .ret ?_
    rw [List.map_take, h2, List.take_left' l, at_v, h1] at hp
    rw [List.map_drop, h2, List.drop_left' l, at_v, h1] at hq
    simp only [List.map_cons, List.map_nil, ← at_fst, ← at_snd, hp, hq]; rfl
  rw [e, hr]

private theorem cb_ev (b : Bool) {ρ : Env (Ctx [.u32] 1)} {m : Binary64} {i : BitVec 32} (hi : ixV 1 ρ = i) (h : SL.vals 1 ρ = [m].reverse) :
    let y := cbS b m (cbY b m (word (cbW i.toNat 0)) (word (cbW i.toNat 1)))
    (kerE 1 2 [cbLd] (cbK b)).evalP rw32 ρ = tupD 2 [y.1, y.2] := by
  intro y
  obtain ⟨r, hr, e⟩ := kerE_eval (k := 2) (cb_ker b) rfl (as := [m]) rfl h (P := fun r => r = [y.1, y.2]) fun g ts h1 h2 => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, at_v, show List.range 1 = [0] from rfl] at h1
    rw [hi, cb_ld] at h2
    obtain ⟨u, v, rfl⟩ : ∃ u v, ts = [u, v] := List.length_eq_two.1 (by simpa using congrArg List.length h2)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
    have k := cbK_w b g (.v 0) u v
    rw [at_v, h1, h2.1, h2.2] at k; exact k
  rw [e, hr]

private theorem t_ev (b : Bool) {ρ : Env (Ctx [] 9)} {s H y : Binary64 × Binary64} {g i δ : Binary64} (h : SL.vals 9 ρ = [s.1, s.2, H.1, H.2, y.1, y.2, g, i, δ].reverse) :
    let t := tkT b s H y
    (kerP 9 5 (tK b)).evalP rw32 ρ = tupD 5 [(tkY b (tkY b y)).1, t.1 * (tkY b y).1, tkN b (tkY b y).1, tkW b t g i δ, tkK t.1 δ i] := by
  intro t
  obtain ⟨r, hr, e⟩ := kerP_eval (k := 5) (t_ker b) (as := [s.1, s.2, H.1, H.2, y.1, y.2, g, i, δ]) rfl h
    (P := fun r => r = [(tkY b (tkY b y)).1, t.1 * (tkY b y).1, tkN b (tkY b y).1, tkW b t g i δ, tkK t.1 δ i]) fun g' h1 => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl] at h1
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h1
    have k := tK_w b g' (.v 0) (.v 1) (.v 2) (.v 3) (.v 4) (.v 5) (.v 6) (.v 7) (.v 8)
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8] at k; exact k
  rw [e, hr]

private theorem ab_ev (b : Bool) {ρ : Env (Ctx [.u32] 3)} {q τ ν : Binary64} {i : BitVec 32} (hi : ixV 3 ρ = i) (h2 : i.toNat < 2) (h : SL.vals 3 ρ = [q, τ, ν].reverse) :
    (kerE 3 2 [abLd] (abK b)).evalP rw32 ρ = tupD 2 [abD' b false i.toNat τ ν, abD' b true i.toNat τ ν * q] := by
  obtain ⟨r, hr, e⟩ := kerE_eval (k := 2) (ab_ker b) rfl (as := [q, τ, ν]) rfl h (P := fun r => r = [abD' b false i.toNat τ ν, abD' b true i.toNat τ ν * q]) fun g ts h1 hw => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, show List.range 3 = [0, 1, 2] from rfl] at h1
    obtain ⟨a0, a1, a2⟩ := h1
    rw [hi, ab_ld h2] at hw
    have k := abK_w b g (.v 0) (.v 1) (.v 2) hw (by rw [abRow, List.length_map, List.length_take, List.length_drop, len_ab]; omega)
    rw [a0, a1, a2] at k; exact k
  rw [e, hr]

private theorem air_ev (b : Bool) {ρ : Env (Ctx [.u32] 1)} {w : Binary64} {i : BitVec 32} (hi : ixV 1 ρ = i) (h63 : i.toNat < 63) (h : SL.vals 1 ρ = [w].reverse) :
    let T := (airRow i.toNat).map dw
    (kerE 1 3 [airyLd] (airyK b)).evalP rw32 ρ = tupD 3 [(arV b T w).1, arL b T w, arD b T w] := by
  intro T
  obtain ⟨r, hr, e⟩ := kerE_eval (k := 3) (air_ker b) rfl (as := [w]) rfl h (P := fun r => r = [(arV b T w).1, arL b T w, arD b T w]) fun g ts h1 h2 => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, show List.range 1 = [0] from rfl] at h1
    rw [hi, air_ld h63] at h2
    have k := airyK_w b g (.v 0) (T := ts) (by
      have := congrArg List.length h2
      rw [List.length_map, List.length_map, airRow, List.length_map, List.length_take, List.length_drop, len_air] at this; omega)
    rw [h2, h1] at k; exact k
  rw [e, hr]

private theorem out_ev (b : Bool) {ρ : Env (Ctx [] 9)} {y p : Binary64 × Binary64} {h l D A B : Binary64} (hρ : SL.vals 9 ρ = [y.1, y.2, p.1, p.2, h, l, D, A, B].reverse) :
    let r := otR b y p h l D A B
    (kerP 9 1 (outK b)).evalP rw32 ρ = tupD 1 [r.1 + r.2] := by
  intro r
  obtain ⟨r', hr, e⟩ := kerP_eval (k := 1) (out_ker b) (as := [y.1, y.2, p.1, p.2, h, l, D, A, B]) rfl hρ (P := fun r' => r' = [r.1 + r.2]) fun g' h1 => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl] at h1
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h1
    have k := outK_w b g' (.v 0) (.v 1) (.v 2) (.v 3) (.v 4) (.v 5) (.v 6) (.v 7) (.v 8)
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8] at k; exact k
  rw [e, hr]

/-! ## The program -/

attribute [local irreducible] kerP kerE

private theorem ucall {Γ ps : List Ty} {k : ℕ} {t : Ty} {n : String} {h : Inline} {body : Exp (ps.reverseAux []) (.tup (f64s k))} {args : Exp Γ (.tup ps)} {p nm : List String}
    {B : Exp ((f64s k).reverseAux Γ) t} {ρ : Env Γ} {l : List Binary64} (H : body.evalP rw32 (Env.nil.pushT (args.evalP rw32 ρ)) = tupD k l) :
    (Exp.unpack (ts := f64s k) (.call n h body args p) B nm).evalP rw32 ρ = B.evalP rw32 (Env.pushT (tupD k l) ρ) := by
  show B.evalP rw32 (Env.pushT (body.evalP rw32 (Env.nil.pushT (args.evalP rw32 ρ))) ρ) = _
  rw [H]

private theorem cb_ev' (b : Bool) {ρ : Env (Ctx [.u32] 1)} {m : Binary64} {i : BitVec 32} (hi : ixV 1 ρ = i) (h : SL.vals 1 ρ = [m].reverse)
    (e : i.toNat = ExecFloat.Binary.toNatBits m / 2 ^ 50) : (kerE 1 2 [cbLd] (cbK b)).evalP rw32 ρ = tupD 2 [(tnY b m).1, (tnY b m).2] := by
  have := cb_ev b hi h
  rw [e] at this; exact this

private theorem ab_ev' (b : Bool) {ρ : Env (Ctx [.u32] 3)} {q τ ν : Binary64} {i : BitVec 32} (hi : ixV 3 ρ = i) (h : SL.vals 3 ρ = [q, τ, ν].reverse)
    (e : i = if decide (word 0 < τ) = true then 1#32 else 0#32) :
    let g := if word 0 < τ then 1 else 0
    (kerE 3 2 [abLd] (abK b)).evalP rw32 ρ = tupD 2 [abD' b false g τ ν, abD' b true g τ ν * q] := by
  intro g
  have eg : i.toNat = g := by rw [e]; show (ite _ _ _ : BitVec 32).toNat = ite _ _ _; simp only [decide_eq_true_eq]; split_ifs <;> rfl
  have := ab_ev b hi (by rw [eg]; show ite _ _ _ < 2; split_ifs <;> norm_num) h
  rw [eg] at this; exact this

private theorem ix_cb (m : Binary64) : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits m) >>> 50).setWidth 32).toNat = ExecFloat.Binary.toNatBits m / 2 ^ 50 := by
  have h : ExecFloat.Binary.toNatBits m < 2 ^ 64 := toNatBits_lt64 m
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

/-- `turnB` on `[r0, δ, i, g, x, n]`. -/
private theorem turnB_ev (b y : Bool) (m x : Binary64) (h8 : tnC b m x < 8) (h63 : tnI b m x y < 63) :
    (turnB b).evalP rw32 (.cons (t := .u32) (BitVec.ofNat 32 (tR y)) (.cons (tD y) (.cons (tI y) (.cons (tG y) (.cons x (.cons m .nil)))))) = tnV b m x y := by
  unfold turnB
  refine (note_ev _ _).trans ?_
  refine (ucall (k := 4) (sq_ev b (m := m) (x := x) (ρ := .cons x (.cons m .nil)) rfl)).trans ?_
  refine (note_ev _ _).trans ?_
  refine (ucall (k := 4) (zm_ev b (z := sqP b (tnZ b m x)) (i := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sqC b (tnZ b m x)))).setWidth 32)
    (ρ := .cons (sqP b (tnZ b m x)) (.cons (t := .u32) ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sqC b (tnZ b m x)))).setWidth 32) .nil)) rfl h8 rfl)).trans ?_
  refine (ucall (k := 2) (cb_ev' b (m := m) (i := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits m) >>> 50).setWidth 32)
    (ρ := .cons m (.cons (t := .u32) ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits m) >>> 50).setWidth 32) .nil)) rfl rfl (ix_cb m))).trans ?_
  refine (ucall (k := 5) (t_ev b (s := sqS b m x) (H := tnH b m x 0) (y := tnY b m) (g := tG y) (i := tI y) (δ := tD y)
    (ρ := .cons (tD y) (.cons (tI y) (.cons (tG y) (.cons (tnY b m).2 (.cons (tnY b m).1 (.cons (tnH b m x 0).2 (.cons (tnH b m x 0).1 (.cons (sqS b m x).2
      (.cons (sqS b m x).1 .nil))))))))) rfl)).trans ?_
  refine (note_ev _ _).trans ?_
  refine (ucall (k := 2) (ab_ev' b (q := (tkY b (tkY b (tnY b m))).1) (τ := tnτ b m x) (ν := tkN b (tkY b (tnY b m)).1) (i := if decide (word 0 < tnτ b m x) = true then 1#32 else 0#32)
    (ρ := .cons (tkN b (tkY b (tnY b m)).1) (.cons (tnτ b m x) (.cons (tkY b (tkY b (tnY b m))).1
      (.cons (t := .u32) (if decide (word 0 < tnτ b m x) = true then 1#32 else 0#32) .nil)))) rfl rfl rfl)).trans ?_
  refine (ucall (k := 3) (air_ev b (w := tnW b m x y) (i := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tkK (tnT b m x).1 (tD y) (tI y)))).setWidth 32 + BitVec.ofNat 32 (tR y))
    (ρ := .cons (tnW b m x y) (.cons (t := .u32) ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tkK (tnT b m x).1 (tD y) (tI y)))).setWidth 32 + BitVec.ofNat 32 (tR y)) .nil)) rfl h63 rfl)).trans ?_
  refine (ucall (k := 1) (out_ev b (y := tnY b m) (p := tnH b m x 16) (h := (arV b ((airRow (tnI b m x y)).map dw) (tnW b m x y)).1) (l := arL b ((airRow (tnI b m x y)).map dw) (tnW b m x y))
    (D := arD b ((airRow (tnI b m x y)).map dw) (tnW b m x y)) (A := tnA b m x) (B := tnB b m x)
    (ρ := .cons (tnB b m x) (.cons (tnA b m x) (.cons (arD b ((airRow (tnI b m x y)).map dw) (tnW b m x y)) (.cons (arL b ((airRow (tnI b m x y)).map dw) (tnW b m x y))
      (.cons (arV b ((airRow (tnI b m x y)).map dw) (tnW b m x y)).1 (.cons (tnH b m x 16).2 (.cons (tnH b m x 16).1 (.cons (tnY b m).2 (.cons (tnY b m).1 .nil))))))))) rfl)).trans ?_
  rfl

/-- **The value of `turnE`.** -/
theorem turn_eval (b y : Bool) {Γ : List Ty} {en ex : Exp Γ .f64} {ρ : Env Γ} {m x : Binary64} (hm : en.evalP rw32 ρ = m) (hx : ex.evalP rw32 ρ = x)
    (h8 : tnC b m x < 8) (h63 : tnI b m x y < 63) : (turnE b y en ex).evalP rw32 ρ = tnV b m x y := by
  subst hm hx
  unfold turnE
  refine (call_ev _ _ _ _ _ _).trans (Eq.trans ?_ (turnB_ev b y _ _ h8 h63))
  cases y <;> rfl

end Mathri.Special.BesselN.F64
