/-
The kernels of `oscB` (`Mathri.Special.BesselN.F64.OscFn`) as programs: `osc_geo_ev`, `osc_far_ev`, `osc_near_ev`, `osc_red_ev`, `osc_ser_ev` and `osc_sum_ev`.
-/
module

public import Mathri.Special.BesselN.F64.OsVal
public import Mathri.Special.BesselN.F64.OscFn
import Mathri.Special.BesselN.F64.SmallJY
import Mathri.Special.BesselJ.F64.IRKit
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.BesselN Mathri.Special.BesselJ.F64 Mathri.Special.F64 Mathri.Special.BesselN.F64.OscFit
open Mathri.IR.SL (word Ctx)
open Mathri.Special.Expint.F64 (nm)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

private theorem geo_ker (b : Bool) : kerOk 2 [] (fun a _ => geoO b a) = true := by cases b <;> decide +kernel
private theorem far_ker (b : Bool) : kerOk 8 [] (fun a _ => farX b a) = true := by cases b <;> decide +kernel
private theorem near_ker (b : Bool) : kerOk 9 [] (fun a _ => nearX b a) = true := by cases b <;> decide +kernel
private theorem red_ker (b : Bool) : kerOk 3 [] (fun a _ => redO b a) = true := by cases b <;> decide +kernel
private theorem ser_ker (b : Bool) : kerOk 2 serLd (serO b) = true := by cases b <;> decide +kernel
private theorem sum_ker (b : Bool) : kerOk 7 scLd (sumO b) = true := by cases b <;> decide +kernel

/-- An operand that is a value. -/
private def IsV (v : Va) : Prop := ∃ l, v = .v l
private theorem IsV.neg {v : Va} (h : IsV v) (g : ℕ → Binary64) : v.neg.at g = -(v.at g) := by obtain ⟨l, rfl⟩ := h; rfl

private theorem mulV {g : ℕ → Binary64} (s : String) (x y : Va) : Wp g (B.mul s x y) fun v => v.at g = x.at g * y.at g ∧ IsV v := (mul_w _ _ _).and fun _ _ _ => ⟨_, rfl⟩
private theorem prdV {g : ℕ → Binary64} (b : Bool) (s : String) (x y : Va) : Wp g (B.prd b s x y) fun v => v.at g = prdD b (x.at g) (y.at g) ∧ IsV v.h :=
  (prd_w _ _ _ _).and (by cases b <;> exact fun _ _ _ => ⟨_, rfl⟩)

private theorem geoO_w (b : Bool) (g : ℕ → Binary64) (i j : ℕ) :
    Wp g (geoO b [.v i, .v j]) fun r => r.map (Va.at g) = let n := g i; let x := g j; let T := oT b n x; let Z := oZ b T; let Q := oQ b Z
      [(oR b n x).1, (oR b n x).2, oU b n x, oG b n x, T.1, T.2, Z.1, Z.2, Q.1, Q.2] := by
  unfold geoO
  refine (sel_w _ _ _ _ _).step fun σ h0 => (mul_w _ _ _).step fun xs h1 => (mulV _ _ _).step fun ns h2 => ?_
  obtain ⟨h2, nv⟩ := h2
  replace h0 : σ.at g = oSg (g j) := h0
  replace h1 : xs.at g = oXs (g j) := by rw [h1, h0]; rfl
  replace h2 : ns.at g = oNs (g i) (g j) := by rw [h2, h0]; rfl
  refine (two_w _ _ _).step fun d h3 => (two_w _ _ _).step fun a h4 => (mdd_w _ _ _ _).step fun p h5 => (nrm_w _ _).step fun s h6 => (rootd_w _ _ _).step fun r hR => ?_
  rw [nv.neg g] at h3
  replace hR : r.at g = oR b (g i) (g j) := by rw [hR, h6, h5, h4, h3, h2, h1]; rfl
  refine (div_w _ _ _).step fun i' hI => (mul_w _ _ _).step fun u hU => (mul_w _ _ _).step fun q h7 => (mul_w _ _ _).step fun qq h8 => (mul_w _ _ _).step fun G hG => ?_
  replace hI : i'.at g = oIr b (g i) (g j) := by rw [hI, ← at_fst, hR]; rfl
  replace hU : u.at g = oU b (g i) (g j) := by rw [hU, h0, hI]; rfl
  replace hG : G.at g = oG b (g i) (g j) := by rw [hG, h8, h7, h2, hI, hU]; rfl
  refine (two_w _ _ _).step fun e h9 => (add_w _ _ _).step fun el h10 => (nrm_w _ _).step fun E hE => (nrm_w _ _).step fun A hA => ?_
  replace hE : E.at g = oE b (g i) (g j) := by rw [hE, at_mk, h10, ← at_fst, ← at_snd, h9, ← at_fst, ← at_snd, hR, h1]; rfl
  replace hA : A.at g = oA (g i) (g j) := by rw [hA, h4, h1, h2]; rfl
  refine (mul_w _ _ _).step fun n2 k0 => (sel_w _ _ _ _ _).step fun mh k1 => (sel_w _ _ _ _ _).step fun ml k2 => (sel_w _ _ _ _ _).step fun kh k3 => (sel_w _ _ _ _ _).step fun kl k4 =>
    (divd_w _ _ _ _).step fun t' k5 => (nrm_w _ _).step fun T hT => ?_
  replace hT : T.at g = oT b (g i) (g j) := by
    rw [k0] at k1 k2 k3 k4
    rw [← at_fst, hR, h2] at k1
    rw [← at_snd, hR] at k2
    rw [← at_fst, ← at_fst, hE, hA] at k3
    rw [← at_snd, ← at_snd, hE, hA] at k4
    rw [hT, k5, at_mk, at_mk, k1, k2, k3, k4]; rfl
  refine (mdd_w _ _ _ _).step fun z' m0 => (nrm_w _ _).step fun Z hZ => (hor_w _ _ _).step fun P hP => ?_
  replace hZ : Z.at g = oZ b (oT b (g i) (g j)) := by rw [hZ, m0, hT]; rfl
  replace hP : P.at g = oP b (oZ b (oT b (g i) (g j))) := by rw [hP, ← at_fst, hZ, List.map_map]; rfl
  refine (mds_w _ _ _ _).step fun a1 m1 => (addP_w _ _ _).step fun a2 m2 => (nrm_w _ _).step fun Q1 hQ1 => (mdd_w _ _ _ _).step fun a3 m3 => (addP_w _ _ _).step fun a4 m4 =>
    (nrm_w _ _).step fun Q hQ => .ret ?_
  replace hQ1 : Q1.at g = oQ₁ b (oZ b (oT b (g i) (g j))) := by rw [hQ1, m2, m1, hZ, hP]; rfl
  replace hQ : Q.at g = oQ b (oZ b (oT b (g i) (g j))) := by rw [hQ, m4, m3, hZ, hQ1]; rfl
  simp only [List.map_cons, List.map_nil, ← at_fst, ← at_snd, hR, hU, hG, hT, hZ, hQ]

private theorem farX_w (b : Bool) (g : ℕ → Binary64) (th tl zh zl qh ql n x : ℕ) :
    Wp g (farX b [.v th, .v tl, .v zh, .v zl, .v qh, .v ql, .v n, .v x]) fun r => r.map (Va.at g) =
      let X := oFx b (g n) (g x) (g th, g tl) (g zh, g zl) (g qh, g ql); [X.1, X.2] := by
  unfold farX
  refine (mdd_w _ _ _ _).step fun c h0 => (mul_w _ _ _).step fun c2 h1 => (two_w _ _ _).step fun e h2 => (mul_w _ _ _).step fun c3 h3 => (add_w _ _ _).step fun l h4 =>
    (nrm_w _ _).step fun C1 h5 => ?_
  replace h5 : C1.at g = oC₁ b (g zh, g zl) (g qh, g ql) := by rw [h5, at_mk, h4, h3, ← at_fst, ← at_snd, ← at_snd, h2, h1, ← at_fst, h0]; rfl
  refine (mdd_w _ _ _ _).step fun a h6 => (mds_w _ _ _ _).step fun a2 h7 => (nrm_w _ _).step fun C2 h8 => (two_w _ _ _).step fun X h9 => (add_w _ _ _).step fun l h10 =>
    (nrm_w _ _).step fun Y h11 => .ret ?_
  replace h8 : C2.at g = oC₂ b (g n) (g th, g tl) (g zh, g zl) (g qh, g ql) := by rw [h8, h7, h6, h5]; rfl
  replace h11 : Y.at g = oFx b (g n) (g x) (g th, g tl) (g zh, g zl) (g qh, g ql) := by rw [h11, at_mk, h10, ← at_fst, ← at_snd, ← at_snd, h9, ← at_fst, h8]; rfl
  simp only [List.map_cons, List.map_nil, ← at_fst, ← at_snd, h11]

private theorem nearX_w (b : Bool) (g : ℕ → Binary64) (th tl zh zl qh ql n rh rl : ℕ) :
    Wp g (nearX b [.v th, .v tl, .v zh, .v zl, .v qh, .v ql, .v n, .v rh, .v rl]) fun r => r.map (Va.at g) =
      let X := oNx b (g n) (g th, g tl) (g zh, g zl) (g qh, g ql) (g rh, g rl); [X.1, X.2] := by
  unfold nearX
  refine (mdd_w _ _ _ _).step fun a h0 => (mul_w _ _ _).step fun m h1 => (mds_w _ _ _ _).step fun c h2 => (addP_w _ _ _).step fun d' h3 => (nrm_w _ _).step fun d h4 =>
    (mdd_w _ _ _ _).step fun x' h5 => (nrm_w _ _).step fun Y h6 => .ret ?_
  replace h6 : Y.at g = oNx b (g n) (g th, g tl) (g zh, g zl) (g qh, g ql) (g rh, g rl) := by rw [h6, h5, h4, h3, h2, h1, h0]; rfl
  simp only [List.map_cons, List.map_nil, ← at_fst, ← at_snd, h6]

private theorem redO_w (b : Bool) (g : ℕ → Binary64) (l rh rl : ℕ) :
    Wp g (redO b [.v l, .v rh, .v rl]) fun r => r.map (Va.at g) = [(osF b (g l) (g rh) (g rl)).1, (osF b (g l) (g rh) (g rl)).2, osK (g l) (g rh)] := by
  unfold redO
  refine (add_w _ _ _).step fun a h0 => (mul_w _ _ _).step fun a1 h1 => (add_w _ _ _).step fun k h2 => (sub_w _ _ _).step fun j h3 => (prdV _ _ _ _).step fun m h4 => ?_
  obtain ⟨h4, mv⟩ := h4
  replace h2 : k.at g = osK (g l) (g rh) := by rw [h2, h1, h0]; rfl
  replace h3 : j.at g = osJ (g l) (g rh) := by rw [h3, h2]; rfl
  refine (two_w _ _ _).step fun d h5 => (two_w _ _ _).step fun e h6 => (sub_w _ _ _).step fun c1 h7 => (add_w _ _ _).step fun c2 h8 => (mul_w _ _ _).step fun c3 h9 => (sub_w _ _ _).step fun c h10 =>
    (add_w _ _ _).step fun f' h11 => (fast_w _ _ _).step fun f h12 => .ret ?_
  rw [mv.neg g] at h5
  replace h12 : f.at g = osF b (g l) (g rh) (g rl) := by
    rw [h12, h11, h10, h9, h8, h7, ← at_fst, ← at_snd, ← at_snd, ← at_snd, h6, ← at_fst, h5, ← at_fst, h4, h3]; rfl
  simp only [List.map_cons, List.map_nil, ← at_fst, ← at_snd, h12, h2]

theorem osc_geo_ev (b : Bool) (n x : Binary64) : (kerP 2 10 (geoO b)).evalP rw32 (.cons x (.cons n .nil)) = tupD 10 (let T := oT b n x; let Z := oZ b T; let Q := oQ b Z
    [(oR b n x).1, (oR b n x).2, oU b n x, oG b n x, T.1, T.2, Z.1, Z.2, Q.1, Q.2]) := by
  obtain ⟨r, hr, e⟩ := kerP_eval (k := 10) (geo_ker b) (as := [n, x]) (ρ := .cons x (.cons n .nil)) rfl rfl (P := fun r => r = let T := oT b n x; let Z := oZ b T; let Q := oQ b Z
    [(oR b n x).1, (oR b n x).2, oU b n x, oG b n x, T.1, T.2, Z.1, Z.2, Q.1, Q.2]) fun g h1 => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, at_v, show List.range 2 = [0, 1] from rfl] at h1
    have k := geoO_w b g 0 1
    rw [h1.1, h1.2] at k; exact k
  rw [e, hr]

theorem osc_far_ev (b : Bool) (n x : Binary64) (T Z Q : Binary64 × Binary64) :
    (kerP 8 2 (farX b)).evalP rw32 (.cons x (.cons n (.cons Q.2 (.cons Q.1 (.cons Z.2 (.cons Z.1 (.cons T.2 (.cons T.1 .nil)))))))) = tupD 2 [(oFx b n x T Z Q).1, (oFx b n x T Z Q).2] := by
  obtain ⟨r, hr, e⟩ := kerP_eval (k := 2) (far_ker b) (as := [T.1, T.2, Z.1, Z.2, Q.1, Q.2, n, x])
    (ρ := .cons x (.cons n (.cons Q.2 (.cons Q.1 (.cons Z.2 (.cons Z.1 (.cons T.2 (.cons T.1 .nil)))))))) rfl rfl (P := fun r => r = [(oFx b n x T Z Q).1, (oFx b n x T Z Q).2]) fun g h1 => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, at_v, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at h1
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := h1
    have k := farX_w b g 0 1 2 3 4 5 6 7
    rw [a0, a1, a2, a3, a4, a5, a6, a7] at k; exact k
  rw [e, hr]

theorem osc_near_ev (b : Bool) (n : Binary64) (T Z Q R : Binary64 × Binary64) :
    (kerP 9 2 (nearX b)).evalP rw32 (.cons R.2 (.cons R.1 (.cons n (.cons Q.2 (.cons Q.1 (.cons Z.2 (.cons Z.1 (.cons T.2 (.cons T.1 .nil))))))))) =
      tupD 2 [(oNx b n T Z Q R).1, (oNx b n T Z Q R).2] := by
  obtain ⟨r, hr, e⟩ := kerP_eval (k := 2) (near_ker b) (as := [T.1, T.2, Z.1, Z.2, Q.1, Q.2, n, R.1, R.2])
    (ρ := .cons R.2 (.cons R.1 (.cons n (.cons Q.2 (.cons Q.1 (.cons Z.2 (.cons Z.1 (.cons T.2 (.cons T.1 .nil))))))))) rfl rfl
    (P := fun r => r = [(oNx b n T Z Q R).1, (oNx b n T Z Q R).2]) fun g h1 => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, at_v, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl] at h1
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1
    have k := nearX_w b g 0 1 2 3 4 5 6 7 8
    rw [a0, a1, a2, a3, a4, a5, a6, a7, a8] at k; exact k
  rw [e, hr]

theorem osc_red_ev (b : Bool) (l rh rl : Binary64) :
    (kerP 3 3 (redO b)).evalP rw32 (.cons rl (.cons rh (.cons l .nil))) = tupD 3 [(osF b l rh rl).1, (osF b l rh rl).2, osK l rh] := by
  obtain ⟨r, hr, e⟩ := kerP_eval (k := 3) (red_ker b) (as := [l, rh, rl]) (ρ := .cons rl (.cons rh (.cons l .nil))) rfl rfl
    (P := fun r => r = [(osF b l rh rl).1, (osF b l rh rl).2, osK l rh]) fun g h1 => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, at_v, show List.range 3 = [0, 1, 2] from rfl] at h1
    obtain ⟨a0, a1, a2⟩ := h1
    have k := redO_w b g 0 1 2
    rw [a0, a1, a2] at k; exact k
  rw [e, hr]

/-! ## The kernels with tables -/

private theorem ser_ws : ldW serLd 0#32 = tP.ws.map word ++ tQ.ws.map word := by
  have a : ((serLd.map fun L => L.ks.map fun k => (L.T.getD ((((if L.o = 0 then 0#32 else 0#32 + BitVec.ofNat 32 L.o) <<< L.s) + BitVec.ofNat 32 k).toNat % L.T.length) 0).toNat).flatten) =
      tP.ws ++ tQ.ws := by decide +kernel
  rw [← List.map_append, ← a, ldW, List.map_flatten, List.map_map]
  congr 1

theorem osc_ser_ev (b : Bool) (u g : Binary64) :
    (kerE 2 2 serLd (serO b)).evalP rw32 (.cons g (.cons u (.cons (t := .u32) 0#32 .nil))) = tupD 2 [osP b u g, osQ b u g] := by
  obtain ⟨r, hr, e⟩ := kerE_eval (k := 2) (ser_ker b) rfl (as := [u, g]) (ρ := .cons g (.cons u (.cons (t := .u32) 0#32 .nil))) rfl rfl
    (P := fun r => r = [osP b u g, osQ b u g]) fun g' ts h1 hw => by
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, show List.range 2 = [0, 1] from rfl] at h1
    rw [show ixV 2 (.cons (t := .f64) g (.cons (t := .f64) u (.cons (t := .u32) 0#32 .nil))) = 0#32 from rfl, ser_ws] at hw
    show Wp g' (serO b [.v 0, .v 1] ts) _
    unfold serO
    refine (sub_w _ _ _).step fun a q0 => (mul_w _ _ _).step fun U q1 => (sub_w _ _ _).step fun a' q2 => (mul_w _ _ _).step fun G q3 => (tri_w _ _ _ _ _).step fun p q4 => (tri_w _ _ _ _ _).step fun q q5 => .ret ?_
    have l : (tP.ws.map word).length = 105 := by rw [List.length_map]; decide +kernel
    replace q1 : U.at g' = osU u := by rw [q1, q0, h1.1]; rfl
    replace q3 : G.at g' = osG g := by rw [q3, q2, h1.2]; rfl
    rw [List.map_cons, List.map_cons, List.map_nil, q4, q5, List.map_take, List.map_drop, hw, List.take_left' l, List.drop_left' l, q1, q3]; rfl
  rw [e, hr]

private theorem sc_ws (j : BitVec 32) : ldW scLd j = [osT j 0, osT j 1, osT j 2, osT j 3] := by
  have len : Sin.F64.TableData.T.ws.length = 1024 := by decide +kernel
  have k : ∀ c < 4, ((j <<< 2) + BitVec.ofNat 32 c).toNat % 1024 = 4 * (j.toNat % 256) + c := fun c hc => by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  show [ldV _ j 0, ldV _ j 1, ldV _ j 2, ldV _ j 3] = _
  have e : ∀ c < 4, ldV ⟨"sin_sincos", Sin.F64.TableData.T.ws, 2, List.range 4, 0⟩ j c = osT j c := fun c hc => by
    show word (Sin.F64.TableData.T.ws.getD (((j <<< 2) + BitVec.ofNat 32 c).toNat % Sin.F64.TableData.T.ws.length) 0).toNat = _
    rw [len, k c hc]; rfl
  rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num)]

private theorem sumO_w (b : Bool) (g : ℕ → Binary64) (fh fl P Q rh rl x : ℕ) {j : BitVec 32} {sh sl ch cl : Va} (h1 : sh.at g = osT j 0) (h2 : sl.at g = osT j 1) (h3 : ch.at g = osT j 2)
    (h4 : cl.at g = osT j 3) :
    Wp g (sumO b [.v fh, .v fl, .v P, .v Q, .v rh, .v rl, .v x] [sh, sl, ch, cl]) fun r => r.map (Va.at g) =
      [osY b (osA b (g rh, g rl) (g x)) (osW b j (g fh, g fl) (g P) (g Q))] := by
  unfold sumO
  refine (mul_w _ _ _).step fun r2 a0 => (ma_w _ _ _ _ _).step fun p1 a1 => (ma_w _ _ _ _ _).step fun p2 a2 => (mul_w _ _ _).step fun cm hC => (ma_w _ _ _ _ _).step fun p3 a3 =>
    (mul_w _ _ _).step fun p4 a4 => (ma_w _ _ _ _ _).step fun p5 a5 => (mul_w _ _ _).step fun sm hS => ?_
  replace a0 : r2.at g = osR2 (g fh, g fl) := a0
  replace hC : cm.at g = osCm b (g fh, g fl) := by rw [hC, a2, a1, a0]; rfl
  replace hS : sm.at g = osSm b (g fh, g fl) := by rw [hS, a5, a4, a3, a0]; rfl
  refine (prdV _ _ _ _).step fun p hp => ?_
  obtain ⟨hp, pv⟩ := hp
  replace hp : p.at g = osPr b j (g fh, g fl) := by rw [hp, h1]; rfl
  refine (two_w _ _ _).step fun v hv => (mul_w _ _ _).step fun e1 b1 => (mul_w _ _ _).step fun e2 b2 => (add_w _ _ _).step fun e3 b3 => (ma_w _ _ _ _ _).step fun e4 b4 => (add_w _ _ _).step fun sn hsn => ?_
  rw [pv.neg g] at hv
  replace hv : v.at g = osV b j (g fh, g fl) := by rw [hv, h3, ← at_fst, hp]; rfl
  replace hsn : sn.at g = osSn b j (g fh, g fl) := by rw [hsn, b4, b3, b2, b1, h1, h3, hC, hS]; rfl
  refine (sub_w _ _ _).step fun l1 c1 => (mul_w _ _ _).step fun l2 c2 => (ma_w _ _ _ _ _).step fun l3 c3 => (sub_w _ _ _).step fun l4 c4 => (mul_w _ _ _).step fun l5 c5 => (mul_w _ _ _).step fun l6 c6 =>
    (sub_w _ _ _).step fun l7 c7 => (add_w _ _ _).step fun lo hlo => ?_
  replace hlo : lo.at g = osLo b j (g fh, g fl) := by rw [hlo, c7, c6, c5, c4, c3, c2, c1, h1, h2, h3, h4, hC, hS, ← at_snd, hp]; rfl
  refine (add_w _ _ _).step fun m1 d1 => (mulV _ _ _).step fun m2 d2 => ?_
  obtain ⟨d2, nv⟩ := d2
  refine (ma_w _ _ _ _ _).step fun m3 d3 => (two_w _ _ _).step fun w d4 => (add_w _ _ _).step fun m4 d5 => (add_w _ _ _).step fun m5 d6 => (nrm_w _ _).step fun W hW => ?_
  rw [nv.neg g, d2, d1, hsn, hlo, ← at_fst, hv] at d3
  replace d4 : w.at g = osW2 b j (g fh, g fl) (g P) (g Q) := by rw [d4, d3, ← at_fst, hv]; rfl
  replace hW : W.at g = osW b j (g fh, g fl) (g P) (g Q) := by rw [hW, at_mk, d6, d5, ← at_fst, ← at_snd, ← at_snd, d4, hv, hlo]; rfl
  refine (divd_w _ _ _ _).step fun q1 e1 => (nrm_w _ _).step fun q2 e2 => (rootd_w _ _ _).step fun a e3 => (sel_w _ _ _ _ _).step fun σ e4 => (mul_w _ _ _).step fun ah e5 => (mul_w _ _ _).step fun al e6 =>
    (mdd_w _ _ _ _).step fun y e7 => (add_w _ _ _).step fun r e8 => .ret ?_
  replace e3 : a.at g = osAm b (g rh, g rl) := by rw [e3, e2, e1]; rfl
  replace e4 : σ.at g = osSo (g x) := e4
  have A : PV.at g ⟨ah, al⟩ = osA b (g rh, g rl) (g x) := by rw [at_mk, e5, e6, ← at_fst, ← at_snd, e3, e4]; rfl
  rw [A, hW] at e7
  rw [List.map_cons, List.map_nil, e8, ← at_fst, ← at_snd, e7]; rfl

theorem osc_sum_ev (b : Bool) (j : BitVec 32) (f R : Binary64 × Binary64) (P Q x : Binary64) :
    (kerE1 7 scLd (sumO b)).evalP rw32 (.cons x (.cons R.2 (.cons R.1 (.cons Q (.cons P (.cons f.2 (.cons f.1 (.cons (t := .u32) j .nil)))))))) = osY b (osA b R x) (osW b j f P Q) := by
  obtain ⟨r, hr, e⟩ := kerE1_eval (sum_ker b) rfl (as := [f.1, f.2, P, Q, R.1, R.2, x])
    (ρ := .cons x (.cons R.2 (.cons R.1 (.cons Q (.cons P (.cons f.2 (.cons f.1 (.cons (t := .u32) j .nil)))))))) rfl rfl
    (P := fun r => r = [osY b (osA b R x) (osW b j f P Q)]) fun g ts h1 hw => by
    rw [show ixV 7 (.cons (t := .f64) x (.cons (t := .f64) R.2 (.cons (t := .f64) R.1 (.cons (t := .f64) Q (.cons (t := .f64) P (.cons (t := .f64) f.2 (.cons (t := .f64) f.1 (.cons (t := .u32) j .nil)))))))) = j from rfl,
      sc_ws] at hw
    obtain ⟨s1, ts, rfl, w1, hw⟩ := List.map_eq_cons_iff.1 hw
    obtain ⟨s2, ts, rfl, w2, hw⟩ := List.map_eq_cons_iff.1 hw
    obtain ⟨s3, ts, rfl, w3, hw⟩ := List.map_eq_cons_iff.1 hw
    obtain ⟨s4, ts, rfl, w4, hw⟩ := List.map_eq_cons_iff.1 hw
    obtain rfl := List.map_eq_nil_iff.1 hw
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, at_v, show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl] at h1
    obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := h1
    have k := sumO_w b g 0 1 2 3 4 5 6 w1 w2 w3 w4
    rw [a0, a1, a2, a3, a4, a5, a6] at k; exact k
  rw [e, hr]; rfl

end Mathri.Special.BesselN.F64
