/-
The kernels of `expB` (`Mathri.Special.BesselN.F64.ExpFn`) as programs: `geo_ev`, `eta_ev`, `ser_ev`, `sum_ev` and `cell_ev`.
-/
module

public import Mathri.Special.BesselN.F64.ExpVal
public import Mathri.Special.BesselN.F64.ExpFn
import Mathri.Special.BesselN.F64.SmallEval
import Mathri.Special.BesselJ.F64.IRKit
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.BesselN Mathri.Special.BesselJ.F64 Mathri.Special.F64 Mathri.Special.BesselN.F64.ExpFit
open Mathri.IR.SL (word Ctx)
open Mathri.Special.Expint.F64 (nm)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 2000000

/-! ## The words of the tables -/

/-- The entry `k` of the row `i` of a table. -/
private def lw (L : Ld) (i : BitVec 32) (k : ℕ) : ℕ := (L.T.getD ((((if L.o = 0 then i else i + BitVec.ofNat 32 L.o) <<< L.s) + BitVec.ofNat 32 k).toNat % L.T.length) 0).toNat

private theorem ldW_lw (Ls : List Ld) (i : BitVec 32) : ldW Ls i = ((Ls.map fun L => L.ks.map (lw L i)).flatten).map word := by
  rw [ldW, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun L _ => ?_
  rw [Function.comp_apply, List.map_map]; rfl

private theorem lw_eq {L : Ld} {n k N : ℕ} (hN : L.T.length = N) (hT : N < 2 ^ 32) (h : 2 ^ L.s * (n + L.o) + k < N) :
    lw L (BitVec.ofNat 32 n) k = (L.T.getD (2 ^ L.s * (n + L.o) + k) 0).toNat := by
  have p : 0 < 2 ^ L.s := by positivity
  have q : n + L.o ≤ 2 ^ L.s * (n + L.o) := Nat.le_mul_of_pos_left _ p
  have e : (((if L.o = 0 then BitVec.ofNat 32 n else BitVec.ofNat 32 n + BitVec.ofNat 32 L.o) <<< L.s) + BitVec.ofNat 32 k).toNat = 2 ^ L.s * (n + L.o) + k := by
    have a : (if L.o = 0 then BitVec.ofNat 32 n else BitVec.ofNat 32 n + BitVec.ofNat 32 L.o).toNat = n + L.o := by
      split_ifs with c
      · rw [c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : L.o < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, a, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega : 2 ^ L.s * (n + L.o) < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
  rw [lw, e, hN, Nat.mod_eq_of_lt h]

private theorem len_s : ProgData.SmallJ.length = 512 := by decide +kernel
private theorem len_j : ProgData.ExpJ.length = 512 := by decide +kernel
private theorem len_y : ProgData.ExpY.length = 1024 := by decide +kernel

private theorem row {L : Ld} {n m N : ℕ} (hN : L.T.length = N) (hT : N < 2 ^ 32) (h : 2 ^ L.s * (n + L.o) + m ≤ N) :
    (List.range m).map (lw L (BitVec.ofNat 32 n)) = (List.range m).map fun k => (L.T.getD (2 ^ L.s * (n + L.o) + k) 0).toNat :=
  List.map_congr_left fun k hk => lw_eq hN hT (by have := List.mem_range.1 hk; omega)

private theorem j_ld {k : ℕ} (hk : k < 6) : (ejLd.map fun L => L.ks.map (lw L (BitVec.ofNat 32 k))).flatten = [scW k 0, scW k 1, scW k 2, scW k 3] ++ ((ejW k).drop 64 ++ (ejW k).take 64) ∧
    (ejW k).length = 68 := by
  have l : ((List.range 64).map fun i => (ProgData.ExpJ.getD (64 * k + i) 0).toNat).length = 64 := by rw [List.length_map, List.length_range]
  constructor
  · have a := row (L := ⟨"jn_small", ProgData.SmallJ, 3, List.range 8, 56⟩) (n := k) (m := 8) len_s (by norm_num) (by show 2 ^ 3 * (k + 56) + 8 ≤ _; omega)
    have b := row (L := ⟨"jn_exp", ProgData.ExpJ, 6, List.range 64, 0⟩) (n := k) (m := 64) len_j (by norm_num) (by show 2 ^ 6 * (k + 0) + 64 ≤ _; omega)
    rw [ejW, List.drop_left' l, List.take_left' l]
    show List.map _ (List.range 8) ++ (List.map _ (List.range 64) ++ []) = _
    rw [a, b, List.append_nil]; rfl
  · rw [ejW, List.length_append, l, List.length_map, List.length_range]
private theorem y_ld {k : ℕ} (hk : k < 6) : (eyLd.map fun L => L.ks.map (lw L (BitVec.ofNat 32 k))).flatten = [scW k 0, scW k 1, scW k 2, scW k 3] ++ eyW k := by
  have a := row (L := ⟨"jn_small", ProgData.SmallJ, 3, List.range 4, 56⟩) (n := k) (m := 4) len_s (by norm_num) (by show 2 ^ 3 * (k + 56) + 4 ≤ _; omega)
  have b := row (L := ⟨"yn_exp", ProgData.ExpY, 7, List.range 128, 0⟩) (n := k) (m := 128) len_y (by norm_num) (by show 2 ^ 7 * (k + 0) + 128 ≤ _; omega)
  have c := row (L := ⟨"yn_exp", ProgData.ExpY, 5, List.range 32, 24⟩) (n := k) (m := 32) len_y (by norm_num) (by show 2 ^ 5 * (k + 24) + 32 ≤ _; omega)
  show List.map _ (List.range 4) ++ (List.map _ (List.range 128) ++ (List.map _ (List.range 32) ++ [])) = _
  rw [a, b, c, List.append_nil]; rfl
private theorem e_ld : ∀ k < 64, (e2Ld.map fun L => L.ks.map (lw L (BitVec.ofNat 32 k))).flatten = [(Exp2.F64.Data.W.T0h.getD k 0).toNat, (Exp2.F64.Data.W.T0l.getD k 0).toNat] := by decide +kernel

/-! ## The kernels -/

private theorem geo_ker (b : Bool) : kerOk 2 [] (fun a _ => geoK b a) = true := by cases b <;> decide +kernel
private theorem eta_ker (b y : Bool) : kerOk 8 [] (fun a _ => etaK b y a) = true := by cases b <;> cases y <;> decide +kernel
private theorem ej_ker (b : Bool) : kerOk 2 ejLd (ejK b) = true := by cases b <;> decide +kernel
private theorem ey_ker (b : Bool) : kerOk 2 eyLd (eyK b) = true := by cases b <;> decide +kernel
private theorem sum_ker (b : Bool) : kerOk 3 e2Ld (sumE b) = true := by cases b <;> decide +kernel

/-- An operand that is a value. -/
private def IsV (v : Va) : Prop := ∃ l, v = .v l
private theorem IsV.neg {v : Va} (h : IsV v) (g : ℕ → Binary64) : v.neg.at g = -(v.at g) := by obtain ⟨l, rfl⟩ := h; rfl

private theorem v0 (l : ℕ) : IsV (.v l) := ⟨l, rfl⟩

private theorem geoK_w (b : Bool) (g : ℕ → Binary64) (i j : ℕ) :
    Wp g (geoK b [.v i, .v j]) fun r => r.map (Va.at g) = let G := geoV b (g i) (x1V (g j)); [G.r.1, G.r.2, G.u, G.w, G.g, G.X.1, G.X.2] := by
  unfold geoK
  refine ((sel_w "x1" (.v j) (.c 0x3b40000000000000) (.c 0x3b40000000000000) (.v j)).and (Q := IsV) fun _ _ _ => ⟨_, rfl⟩).bind fun x hx => ?_
  obtain ⟨hx, nx⟩ := hx
  replace hx : x.at g = x1V (g j) := hx
  refine (two_w _ _ _).bind fun d hd => (two_w _ _ _).bind fun a ha => (mdd_w _ _ _ _).bind fun p hp => (nrm_w _ _).bind fun s hs => (rootd_w _ _ _).bind fun r hr =>
    (div_w _ _ _).bind fun u hu => (div_w _ _ _).bind fun q hq => (mul_w _ _ _).bind fun w hw => (mul_w _ _ _).bind fun v hv => (mul_w _ _ _).bind fun vv hvv =>
    (mul_w _ _ _).bind fun G hG => (two_w _ _ _).bind fun t ht => (add_w _ _ _).bind fun l hl => (div_w _ _ _).bind fun q' hq' => (prd_w _ _ _ _).bind fun p' hp' =>
    (sub_w _ _ _).bind fun c1 h1 => (sub_w _ _ _).bind fun c2 h2 => (add_w _ _ _).bind fun c3 h3 => (div_w _ _ _).bind fun c4 h4 => (fast_w _ _ _).bind fun X hX => .ret ?_
  rw [nx.neg g] at hd
  have R : r.at g = xrV b (g i) (x1V (g j)) := by rw [hr, hs, hp, hd, ha, hx, at_v]; rfl
  have U : u.at g = xuV (xrV b (g i) (x1V (g j))).1 := by rw [hu, ← at_fst, R]; rfl
  have W : w.at g = xwV (g i) (xrV b (g i) (x1V (g j))).1 := by rw [hw, hq, ← at_fst, R]; rfl
  have GG : G.at g = xgV (g i) (xuV (xrV b (g i) (x1V (g j))).1) := by rw [hG, hvv, hv, U]; rfl
  have T : t.at g = t2s (g i) (xrV b (g i) (x1V (g j))).1 := by rw [ht, ← at_fst, R]; rfl
  have XX : X.at g = xxV b (g i) (x1V (g j)) (xrV b (g i) (x1V (g j))) := by
    rw [hX, h4, h3, h2, h1, hl, ← at_fst, ← at_fst, ← at_snd, ← at_snd, ← at_snd, hp', hq', ← at_fst, T, R, hx]; rfl
  simp only [List.map_cons, List.map_nil, ← at_fst, ← at_snd, R, U, W, GG, XX]; rfl

private theorem etaK_w (b y : Bool) (g : ℕ → Binary64) (n rh rl u Xh Xl h l : ℕ) :
    Wp g (etaK b y [.v n, .v rh, .v rl, .v u, .v Xh, .v Xl, .v h, .v l]) fun r => r.map (Va.at g) =
      let c := ecV y (etV b (g n) (g rh, g rl) (g Xh, g Xl) (g h, g l)); [dlV b c.1 c.2, amV y (g u), kwV c.1] := by
  unfold etaK
  refine (div_w _ _ _).bind fun c0 h0 => (add_w _ _ _).bind fun c hc => (prd_w _ _ _ _).bind fun p hp => (two_w _ _ _).bind fun e he => (mul_w _ _ _).bind fun m1 hm1 =>
    (add_w _ _ _).bind fun m2 hm2 => (sub_w _ _ _).bind fun m hm => (add_w _ _ _).bind fun e2 he2 => (nrm_w _ _).bind fun E hE => ?_
  have EE : E.at g = etV b (g n) (g rh, g rl) (g Xh, g Xl) (g h, g l) := by
    rw [hE, at_mk, he2, hm, hm2, hm1, hc, h0, ← at_fst, ← at_snd, ← at_snd, hp, he, ← at_fst, hp]; rfl
  refine ((sel_w _ _ _ _ _).and (Q := IsV) fun _ _ _ => ⟨_, rfl⟩).bind fun eh h1 => ((sel_w _ _ _ _ _).and (Q := IsV) fun _ _ _ => ⟨_, rfl⟩).bind fun el h2 => ?_
  obtain ⟨h1, v1⟩ := h1
  obtain ⟨h2, v2⟩ := h2
  rw [← at_fst, EE] at h1 h2
  rw [← at_snd, EE] at h2
  have A : ((if y then eh else eh.neg).at g, (if y then el else el.neg).at g) = ecV y (etV b (g n) (g rh, g rl) (g Xh, g Xl) (g h, g l)) := by
    unfold ecV
    cases y
    · simp only [Bool.false_eq_true, ite_false, v1.neg g, v2.neg g, h1, h2]; rfl
    · simp only [ite_true, h1, h2]; rfl
  dsimp only
  generalize (if y then eh else eh.neg) = eh at *
  generalize (if y then el else el.neg) = el at *
  refine (mul_w _ _ _).bind fun k0 q0 => (add_w _ _ _).bind fun k q1 => (sub_w _ _ _).bind fun j q2 => (ma_w _ _ _ _ _).bind fun r q3 => (mul_w _ _ _).bind fun t q4 =>
    (sub_w _ _ _).bind fun t' q5 => (add_w _ _ _).bind fun d q6 => (sqrt_w _ _).bind fun s q7 => (mul_w _ _ _).bind fun a q8 => .ret ?_
  rw [← A]
  simp only [List.map_cons, List.map_nil, q8, q7, q6, q5, q4, q3, q2, q1, q0]; rfl

private theorem list4 {T : List Va} {g : ℕ → Binary64} {a b c d : ℕ} {l : List ℕ} (h : T.map (Va.at g) = ([a, b, c, d] ++ l).map word) :
    ∃ A B C D cs, T = A :: B :: C :: D :: cs ∧ A.at g = word a ∧ B.at g = word b ∧ C.at g = word c ∧ D.at g = word d ∧ cs.map (Va.at g) = l.map word := by
  obtain ⟨A, T, rfl, h1, h⟩ := List.map_eq_cons_iff.1 h
  obtain ⟨B, T, rfl, h2, h⟩ := List.map_eq_cons_iff.1 h
  obtain ⟨C, T, rfl, h3, h⟩ := List.map_eq_cons_iff.1 h
  obtain ⟨D, T, rfl, h4, h⟩ := List.map_eq_cons_iff.1 h
  exact ⟨A, B, C, D, T, rfl, h1, h2, h3, h4, h⟩

theorem expo_ser_ev (b y : Bool) {k : ℕ} (hk : k < 6) (gv wv : Binary64) :
    (if y then kerE1 2 eyLd (eyK b) else kerE1 2 ejLd (ejK b)).evalP rw32 (.cons wv (.cons gv (.cons (t := .u32) (BitVec.ofNat 32 k) .nil))) = serV b y k gv wv := by
  cases y with
  | false =>
    obtain ⟨r, hr, e⟩ := kerE1_eval (ej_ker b) rfl (as := [gv, wv]) (ρ := .cons wv (.cons gv (.cons (t := .u32) (BitVec.ofNat 32 k) .nil))) rfl rfl
      (P := fun r => r = [serV b false k gv wv]) fun g ts h1 hw => by
      simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, show List.range 2 = [0, 1] from rfl] at h1
      rw [show ixV 2 (.cons (t := .f64) wv (.cons (t := .f64) gv (.cons (t := .u32) (BitVec.ofNat 32 k) .nil))) = BitVec.ofNat 32 k from rfl, ldW_lw, (j_ld hk).1] at hw
      obtain ⟨A, B, C, D, cs, rfl, a1, a2, a3, a4, a5⟩ := list4 hw
      show Wp g (ejK b [.v 0, .v 1] (A :: B :: C :: D :: cs)) _
      unfold ejK
      refine (sub_w _ _ _).bind fun t0 q0 => (mul_w _ _ _).bind fun t q1 => (sub_w _ _ _).bind fun s0 q2 => (mul_w _ _ _).bind fun s q3 => (tri_w _ _ _ _ _).bind fun r q4 => .ret ?_
      have L := (j_ld hk).2
      have dl : ((ejW k).drop 64).length = 4 := by rw [List.length_drop, L]
      have ec : (cs.drop 4 ++ cs.take 4).map (Va.at g) = (ejW k).map word := by
        rw [List.map_append, List.map_drop, List.map_take, a5, ← List.map_drop, ← List.map_take, ← List.map_append, List.drop_left' dl, List.take_left' dl, List.take_append_drop]
      rw [List.map_cons, List.map_nil, q4, ec, q3, q2, q1, q0, a1, a2, a3, a4, h1.1, h1.2]; rfl
    rw [ite_eq_right Bool.false_ne_true, e, hr]; rfl
  | true =>
    obtain ⟨r, hr, e⟩ := kerE1_eval (ey_ker b) rfl (as := [gv, wv]) (ρ := .cons wv (.cons gv (.cons (t := .u32) (BitVec.ofNat 32 k) .nil))) rfl rfl
      (P := fun r => r = [serV b true k gv wv]) fun g ts h1 hw => by
      simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, show List.range 2 = [0, 1] from rfl] at h1
      rw [show ixV 2 (.cons (t := .f64) wv (.cons (t := .f64) gv (.cons (t := .u32) (BitVec.ofNat 32 k) .nil))) = BitVec.ofNat 32 k from rfl, ldW_lw, y_ld hk] at hw
      obtain ⟨A, B, C, D, cs, rfl, a1, a2, a3, a4, a5⟩ := list4 hw
      show Wp g (eyK b [.v 0, .v 1] (A :: B :: C :: D :: cs)) _
      unfold eyK
      refine (sub_w _ _ _).bind fun t0 q0 => (mul_w _ _ _).bind fun t q1 => (sub_w _ _ _).bind fun s0 q2 => (mul_w _ _ _).bind fun s q3 => (tri_w _ _ _ _ _).bind fun r q4 => .ret ?_
      rw [List.map_cons, List.map_nil, q4, a5, q3, q2, q1, q0, a1, a2, a3, a4, h1.1, h1.2]; rfl
    rw [ite_eq_left rfl, e, hr]; rfl

theorem expo_sum_ev (b : Bool) {i : BitVec 32} (hi : i.toNat < 64) (d a E : Binary64) :
    (kerE1 3 e2Ld (sumE b)).evalP rw32 (.cons E (.cons a (.cons d (.cons (t := .u32) i .nil)))) = (seV b d a E (thV i.toNat) (tlV i.toNat)).1 + (seV b d a E (thV i.toNat) (tlV i.toNat)).2 := by
  obtain ⟨r, hr, e⟩ := kerE1_eval (sum_ker b) rfl (as := [d, a, E]) (ρ := .cons E (.cons a (.cons d (.cons (t := .u32) i .nil)))) rfl rfl
    (P := fun r => r = [(seV b d a E (thV i.toNat) (tlV i.toNat)).1 + (seV b d a E (thV i.toNat) (tlV i.toNat)).2]) fun g ts h1 hw => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, show List.range 3 = [0, 1, 2] from rfl] at h1
    rw [show ixV 3 (.cons (t := .f64) E (.cons (t := .f64) a (.cons (t := .f64) d (.cons (t := .u32) i .nil)))) = BitVec.ofNat 32 i.toNat by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl, ldW_lw, e_ld _ hi] at hw
    obtain ⟨h, l, rfl⟩ : ∃ h l, ts = [h, l] := List.length_eq_two.1 (by simpa using congrArg List.length hw)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hw
    show Wp g (sumE b [.v 0, .v 1, .v 2] [h, l]) _
    unfold sumE
    refine (hor_w _ _ _).bind fun p q0 => (mul_w _ _ _).bind fun d2 q1 => (mul_w _ _ _).bind fun t q2 => (add_w _ _ _).bind fun x q3 => (add_w _ _ _).bind fun c1 q4 => (mul_w _ _ _).bind fun c2 q5 =>
      (add_w _ _ _).bind fun c q6 => (mul_w _ _ _).bind fun v1 q7 => (add_w _ _ _).bind fun v2 q8 => (fast_w _ _ _).bind fun v q9 => (prd_w _ _ _ _).bind fun r qr => (mul_w _ _ _).bind fun s1 qs =>
      (add_w _ _ _).bind fun s2 qt => (add_w _ _ _).bind fun s qu => .ret ?_
    have X : x.at g = exV b d := by rw [q3, q2, q1, q0, h1.1]; rfl
    have V : v.at g = fastD (thV i.toNat) (tlV i.toNat + thV i.toNat * (exV b d + E + exV b d * E)) := by rw [q9, q8, q7, q6, q5, q4, X, h1.2.2, hw.1, hw.2]; rfl
    rw [List.map_cons, List.map_nil, qu, qt, qs, ← at_fst, ← at_snd, ← at_snd, qr, ← at_fst, V, h1.2.1]; rfl
  rw [e, hr]; rfl

theorem expo_cell_ev (g u : Binary64) : cellE.evalP rw32 (.cons g (.cons u .nil)) = BitVec.ofNat 32 (cellN g u) := by
  have e : cellE.evalP rw32 (.cons g (.cons u .nil)) =
      if decide (word 0x3fa1f7047dc11f70 < u) = true then (if decide (word 0x3fabacf914c1bad0 < u) = true then 5#32 else if decide (word 0x3fa642c8590b2164 < u) = true then 4#32 else 3#32)
      else if decide (word 0x3fab22d0e5604189 < g) = true then 2#32 else if decide (word 0x3fa0e5604189374c < g) = true then 1#32 else 0#32 := rfl
  rw [e, lt_ite, lt_ite, lt_ite, lt_ite, lt_ite, cellN]
  split_ifs <;> rfl

theorem expo_geo_ev (b : Bool) (n x : Binary64) : let G := geoV b n (x1V x)
    (kerP 2 7 (geoK b)).evalP rw32 (.cons x (.cons n .nil)) = tupD 7 [G.r.1, G.r.2, G.u, G.w, G.g, G.X.1, G.X.2] := by
  intro G
  obtain ⟨r, hr, e⟩ := kerP_eval (k := 7) (geo_ker b) (as := [n, x]) (ρ := .cons x (.cons n .nil)) rfl rfl (P := fun r => r = [G.r.1, G.r.2, G.u, G.w, G.g, G.X.1, G.X.2]) fun g h1 => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, at_v, show List.range 2 = [0, 1] from rfl] at h1
    have k := geoK_w b g 0 1
    rw [h1.1, h1.2] at k; exact k
  rw [e, hr]

theorem expo_eta_ev (b y : Bool) (n rh rl u Xh Xl h l : Binary64) : let c := ecV y (etV b n (rh, rl) (Xh, Xl) (h, l))
    (kerP 8 3 (etaK b y)).evalP rw32 (.cons l (.cons h (.cons Xl (.cons Xh (.cons u (.cons rl (.cons rh (.cons n .nil)))))))) = tupD 3 [dlV b c.1 c.2, amV y u, kwV c.1] := by
  intro c
  obtain ⟨r, hr, e⟩ := kerP_eval (k := 3) (eta_ker b y) (as := [n, rh, rl, u, Xh, Xl, h, l]) (ρ := .cons l (.cons h (.cons Xl (.cons Xh (.cons u (.cons rl (.cons rh (.cons n .nil)))))))) rfl rfl
    (P := fun r => r = [dlV b c.1 c.2, amV y u, kwV c.1]) fun g h1 => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, at_v, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at h1
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := h1
    have k := etaK_w b y g 0 1 2 3 4 5 6 7
    rw [a0, a1, a2, a3, a4, a5, a6, a7] at k; exact k
  rw [e, hr]

end Mathri.Special.BesselN.F64
