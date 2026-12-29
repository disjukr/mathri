/-
The straight-line programs of the binary64 Fresnel integrals from `47/8` on: their ideals and the bounds of their errors, on
two ranges, `a < 2^21` (`κ = false`) and `2^21 ≤ a < 2^53` (`κ = true`).
-/
module

public import Mathri.Special.Fresnel.F64.Kit
public import Mathri.Special.Fresnel.F64.AsyPoly
public import Mathri.Special.Fresnel.F64.Trig
import Mathri.Special.Fresnel.F64.Small
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Fresnel.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.Fresnel FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Finset

set_option exponentiation.threshold 2000

/-! ## The ideals -/

set_option maxRecDepth 4000 in
private theorem idA (b : Bool) (r h d : Binary64) (R H D : ℝ) :
    (SL.irun (if b then farAOps else farAOpsN) [r, h, d] [R, H, D]).getD 0 0 = R ^ 3 * evw fGW (R ^ 4) ∧
      (SL.irun (if b then farAOps else farAOpsN) [r, h, d] [R, H, D]).getD 3 0 = D + R * evw fFW (R ^ 4) ∧
      (SL.irun (if b then farAOps else farAOpsN) [r, h, d] [R, H, D]).getD 2 0 = H + (D + R * evw fFW (R ^ 4)) := by
  cases b <;> refine ⟨?_, ?_, ?_⟩ <;>
  simp only [Bool.false_eq_true, ite_false, ite_true, farAOps, farAOpsN, fGW, fFW, SL.irun, SL.Op.ideal, SL.Arg.ideal, List.getD_cons_zero,
    List.getD_cons_succ, List.cons_append, List.nil_append, evw] <;> ring

theorem th_word : Fin64 (d64 wTh) ∧ val (d64 wTh) = 3 / 2 := by
  have h := of_decodes (w := wTh) (q := 3 / 2) (by decide +kernel)
  push_cast at h; exact h
private theorem th_word' : val (SL.word 0x3ff8000000000000) = 3 / 2 := th_word.2

private theorem idTr (b : Bool) (f l : Binary64) (F L : ℝ) :
    (SL.irun (if b then farTOps else farTOpsN) [f, l] [F, L]).getD 0 0 = mT F ∧
      (SL.irun (if b then farTOps else farTOpsN) [f, l] [F, L]).getD (if b then 1 else 2) 0 = F * evw tSW (F ^ 2) + L * (3 / 2) := by
  cases b <;> refine ⟨?_, ?_⟩ <;>
  simp only [Bool.false_eq_true, ite_false, ite_true, farTOps, farTOpsN, mT, tSW, tCW, SL.irun, SL.Op.ideal, SL.Arg.ideal, List.getD_cons_zero,
    List.getD_cons_succ, List.cons_append, List.nil_append, evw, th_word'] <;> ring

private theorem idZ (b : Bool) (h fh f1 fa ga u ul y : Binary64) (H FH F1 FA GA U UL Y : ℝ) :
    (SL.irun (if b then farSOps else farSOpsN) [h, fh, f1, fa, ga, u, ul, y] [H, FH, F1, FA, GA, U, UL, Y]).getD (if b then 4 else 7) 0 +
      (SL.irun (if b then farSOps else farSOpsN) [h, fh, f1, fa, ga, u, ul, y] [H, FH, F1, FA, GA, U, UL, Y]).getD 0 0 =
        H + (FH * U + F1 * U + FA * UL + GA * Y) := by
  cases b <;>
  simp only [Bool.false_eq_true, ite_false, ite_true, farSOps, farSOpsN, SL.irun, SL.Op.ideal, SL.Op.eval, SL.Arg.ideal, SL.Arg.get,
    List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append] <;> ring

/-! ## The bounds -/

/-- The greatest `1/a`. -/
def rmN (κ : Bool) : ℕ := if κ then 2 ^ 235 else 2 ^ 256 * 8 / 47 + 1

def rA (κ : Bool) : SL.AV := ⟨rmN κ, 0, rmN κ / 2 ^ 53 + 2 ^ 57, 0, 1074⟩
def hA (κ : Bool) : SL.AV := ⟨rmN κ * 1001 / 4000 + 1, 0, 0, 0, if κ then 1074 else 52⟩
def dA (κ : Bool) : SL.AV := ⟨rmN κ / 2 ^ 26 + 1, 0, rmN κ / 2 ^ 77, 0, 1074⟩
def fT (κ : Bool) : SL.AV := if κ then ⟨2 ^ 255, 0, 2 ^ 203, 0, 1074⟩ else ⟨2 ^ 255 + 2 ^ 244, 0, 2 ^ 202 + 2 ^ 192, 0, 1074⟩
def lT (κ : Bool) : SL.AV := if κ then ⟨0, 0, 0, 0, 0⟩ else ⟨2 ^ 244, 0, 0, 0, 1074⟩
def tT (κ : Bool) : SL.AV := ⟨3 * 2 ^ 254, 0, if κ then 2 ^ 205 else 0, 0, 1074⟩

def auA (b κ : Bool) (i : ℕ) : Option SL.AV := avAt oneCfg (if b then farAOps else farAOpsN) [rA κ, hA κ, dA κ] i
def trA (b κ : Bool) (i : ℕ) : Option SL.AV := avAt oneCfg (if b then farTOps else farTOpsN) [fT κ, lT κ] i

/-- `y` by one more operation, on `[t, sl, m]`. -/
def yE : List SL.Op := [.add (.v 0) (.v 1)]
def yO : List SL.Op := [.sub (.v 2) (.c 0x3ff0000000000000)]

def oneAV : SL.AV := ⟨2 ^ 256, 0, 0, 0, 0⟩
def halfAV : SL.AV := ⟨2 ^ 255, 2 ^ 255, 0, 0, 1⟩

/-- The value `i` is at most `2`. -/
def bdOK (ops : List SL.Op) (as : List SL.AV) (i : ℕ) : Bool :=
  match avAt oneCfg ops as i with
  | some a => decide (a.m + a.e ≤ 2 ^ 257)
  | none => false

private theorem bd_spec {ops : List SL.Op} {as : List SL.AV} {i : ℕ} (h : bdOK ops as i = true) {xs : List Binary64} {Xs : List ℝ}
    (hg : SL.Goods 1 as xs Xs) : |val (out ops xs i)| ≤ 2 := by
  unfold bdOK at h
  split at h
  swap; · exact absurd h Bool.false_ne_true
  rename_i a ha
  obtain ⟨-, H⟩ := at_good oneCfg_ok ha hg
  have h1 := H.m
  have h2 := H.e
  rw [SL.S_eq, one_pow, mul_one] at h1 h2
  have h3 : ((a.m : ℝ) + a.e) ≤ 2 ^ 257 := by exact_mod_cast of_decide_eq_true h
  have h4 := abs_add_le (val (out ops xs i) - (SL.irun ops xs Xs).getD i 0) ((SL.irun ops xs Xs).getD i 0)
  rw [sub_add_cancel] at h4
  refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_) (by positivity : (0 : ℝ) < 2 ^ 256)
  rw [add_mul]
  exact (add_le_add h2 h1).trans ((by linarith only [h3] : (a.e : ℝ) + a.m ≤ 2 ^ 257).trans (by norm_num))

/-- The error of the last program is at most `7/8·2^-55`, and `F ≤ 57/1024`, `G ≤ 1/1024`. -/
def farChk (b κ odd : Bool) : Bool :=
  match auA b κ 0, auA b κ 3, auA b κ 2, trA b κ 0, trA b κ (if b then 1 else 2) with
  | some g, some f1, some f, some m, some s =>
    match avAt oneCfg (if odd then yO else yE) [tT κ, s, m] 0 with
    | some y =>
      let as := [halfAV, hA κ, f1, f, g, if odd then tT κ else oneAV, if odd then s else m, y]
      erOK oneCfg (if b then farSOps else farSOpsN) as 0 0 (7 * 2 ^ 198) && erOK oneCfg (if b then farSOps else farSOpsN) as (if b then 4 else 7) 0 0 &&
        bdOK (if b then farSOps else farSOpsN) as 0 && bdOK (if b then farSOps else farSOpsN) as (if b then 4 else 7) &&
        decide (f.p = 0 ∧ f.m ≤ 57 * 2 ^ 246 ∧ g.p = 0 ∧ g.m ≤ 1 * 2 ^ 246)
    | none => false
  | _, _, _, _, _ => false

theorem farChk_ok : ∀ b κ odd : Bool, farChk b κ odd = true := by decide +kernel

private theorem good_neg {a : SL.AV} {x : Binary64} {X : ℝ} (h : a.Good 1 x X) : a.Good 1 (-x) (-X) := by
  obtain ⟨f, hm, hl, he, hg⟩ := h
  refine ⟨neg_fin f, by rw [abs_neg]; exact hm, by rw [abs_neg]; exact hl, ?_, fun k => ?_⟩
  · rw [val_neg f, show -val x - -X = -(val x - X) by ring, abs_neg]; exact he
  · obtain ⟨n, hn⟩ := hg k
    exact ⟨-n, by rw [val_neg f, neg_mul, hn]; push_cast; ring⟩

private theorem good_one : oneAV.Good 1 (d64 wO.toNat) 1 := by
  have h := of_decodes (w := wO.toNat) (q := 1) (by decide +kernel)
  obtain ⟨f, v⟩ := h
  rw [Rat.cast_one] at v
  refine good_of f (by rw [abs_one]; push_cast; norm_num) (by rw [abs_one]; push_cast; norm_num) (by rw [v, sub_self, abs_zero]; norm_num)
    fun _ => ⟨1, by rw [v]; norm_num⟩

private theorem one_word' : val (SL.word 0x3ff0000000000000) = 1 := by
  have h := (of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)).2
  rw [Rat.cast_one] at h; exact h

private theorem good_y (odd : Bool) {t s m y : SL.AV} {x1 x2 x3 : Binary64} {X1 X2 X3 : ℝ} (hy : avAt oneCfg (if odd then yO else yE) [t, s, m] 0 = some y)
    (g1 : t.Good 1 x1 X1) (g2 : s.Good 1 x2 X2) (g3 : m.Good 1 x3 X3) :
    y.Good 1 (if odd then x3 - d64 wO.toNat else x1 + x2) (if odd then X3 - 1 else X1 + X2) := by
  have h := at_good oneCfg_ok hy (show SL.Goods 1 [t, s, m] [x1, x2, x3] [X1, X2, X3] from ⟨g1, g2, g3, trivial⟩)
  cases odd
  · have e : (SL.irun (if false = true then yO else yE) [x1, x2, x3] [X1, X2, X3]).getD 0 0 = X1 + X2 := by
      simp only [Bool.false_eq_true, ite_false, yE, SL.irun, SL.Op.ideal, SL.Arg.ideal, List.getD_cons_zero, List.getD_cons_succ, List.cons_append]
    rw [e] at h; exact h
  · have e : (SL.irun (if true = true then yO else yE) [x1, x2, x3] [X1, X2, X3]).getD 0 0 = X3 - 1 := by
      simp only [ite_true, yO, SL.irun, SL.Op.ideal, SL.Arg.ideal, List.getD_cons_zero, List.getD_cons_succ, List.cons_append, one_word']
    rw [e] at h; exact h

/-- A bound of an ideal. -/
private theorem good_le {a : SL.AV} {x : Binary64} {X : ℝ} (h : a.Good 1 x X) {n : ℕ} (hm : a.m ≤ n * 2 ^ 246) : |X| ≤ n / 1024 := by
  have := h.2.m
  rw [SL.S_eq, one_pow, mul_one] at this
  have k : (a.m : ℝ) ≤ n * 2 ^ 246 := by exact_mod_cast hm
  refine le_of_mul_le_mul_right (this.trans (k.trans (le_of_eq (by ring)))) (by positivity : (0 : ℝ) < 2 ^ 256)

private theorem comF_eq (b : Bool) (h fh f1 F G u ul y : Binary64) : comF b h fh f1 F G u ul y =
    out (if b then farSOps else farSOpsN) [h, fh, f1, F, G, u, ul, y] (if b then 4 else 7) +
      out (if b then farSOps else farSOpsN) [h, fh, f1, F, G, u, ul, y] 0 := by cases b <;> rfl

/-- **The far program on the words**, from the bounds of its inputs. -/
theorem com_near {b κ odd : Bool} {r h d f l t hh : Binary64} {R H D F L T HH : ℝ} (gr : (rA κ).Good 1 r R) (gh : (hA κ).Good 1 h H)
    (gd : (dA κ).Good 1 d D) (gf : (fT κ).Good 1 f F) (gl : (lT κ).Good 1 l L) (gt : (tT κ).Good 1 t T) (ghh : halfAV.Good 1 hh HH) :
    let q := trigF b f l
    let w := auxF b r h d
    let A := H + (D + R * evw fFW (R ^ 4))
    let G := R ^ 3 * evw fGW (R ^ 4)
    let sl := F * evw tSW (F ^ 2) + L * (3 / 2)
    ∃ z, val (comF b hh h w.2.1 w.2.2 w.1 (if odd then t else d64 wO.toNat) (if odd then q.2 else -q.1)
        (if odd then q.1 - d64 wO.toNat else t + q.2)) = Model.roundAt fmt z ∧
      Fin64 (comF b hh h w.2.1 w.2.2 w.1 (if odd then t else d64 wO.toNat) (if odd then q.2 else -q.1)
        (if odd then q.1 - d64 wO.toNat else t + q.2)) ∧
      |z - (HH + (if odd then A * (T + sl) + G * (mT F - 1) else A * (1 - mT F) + G * (T + sl)))| ≤ 7 / 8 / 2 ^ 55 ∧ |A| ≤ 57 / 1024 ∧ |G| ≤ 1 / 1024 := by
  have K := farChk_ok b κ odd
  unfold farChk at K
  split at K
  swap; · exact absurd K Bool.false_ne_true
  rename_i g f1 fa m s hg hf1 hf hm hs
  split at K
  swap; · exact absurd K Bool.false_ne_true
  rename_i y hy
  obtain ⟨K1, K2⟩ := Bool.and_eq_true_iff.1 K
  obtain ⟨K1, K4⟩ := Bool.and_eq_true_iff.1 K1
  obtain ⟨K1, K3⟩ := Bool.and_eq_true_iff.1 K1
  obtain ⟨K0, K1⟩ := Bool.and_eq_true_iff.1 K1
  obtain ⟨k1, k2, k3, k4⟩ := of_decide_eq_true K2
  have GA : SL.Goods 1 [rA κ, hA κ, dA κ] [r, h, d] [R, H, D] := ⟨gr, gh, gd, trivial⟩
  have GT : SL.Goods 1 [fT κ, lT κ] [f, l] [F, L] := ⟨gf, gl, trivial⟩
  have Gg := at_good oneCfg_ok hg GA
  have Gf1 := at_good oneCfg_ok hf1 GA
  have Gf := at_good oneCfg_ok hf GA
  have Gm := at_good oneCfg_ok hm GT
  have Gs := at_good oneCfg_ok hs GT
  rw [(idA b r h d R H D).1] at Gg
  rw [(idA b r h d R H D).2.1] at Gf1
  rw [(idA b r h d R H D).2.2] at Gf
  rw [(idTr b f l F L).1] at Gm
  rw [(idTr b f l F L).2] at Gs
  have Gy := good_y odd hy gt Gs Gm
  have bA := good_le Gf k2
  have bG := good_le Gg k4
  rw [Nat.cast_ofNat] at bA; rw [Nat.cast_one] at bG
  have e1 : ∀ i, (if b then out farTOps [f, l] i else out farTOpsN [f, l] i) = out (if b then farTOps else farTOpsN) [f, l] i := fun i => by cases b <;> rfl
  -- the inputs of the last program
  have Gu : (if odd then tT κ else oneAV).Good 1 (if odd then t else d64 wO.toNat) (if odd then T else 1) := by
    cases odd
    · exact good_one
    · exact gt
  have Gul : (if odd then s else m).Good 1 (if odd then out (if b then farTOps else farTOpsN) [f, l] (if b then 1 else 2) else -out (if b then farTOps else farTOpsN) [f, l] 0)
      (if odd then F * evw tSW (F ^ 2) + L * (3 / 2) else -mT F) := by
    cases odd
    · exact good_neg Gm
    · exact Gs
  set f1' := out (if b then farAOps else farAOpsN) [r, h, d] 3
  set fa' := out (if b then farAOps else farAOpsN) [r, h, d] 2
  set g' := out (if b then farAOps else farAOpsN) [r, h, d] 0
  set m' := out (if b then farTOps else farTOpsN) [f, l] 0
  set s' := out (if b then farTOps else farTOpsN) [f, l] (if b then 1 else 2)
  set A1 := D + R * evw fFW (R ^ 4)
  set G0 := R ^ 3 * evw fGW (R ^ 4)
  set sl := F * evw tSW (F ^ 2) + L * (3 / 2)
  have GZ : SL.Goods 1 [halfAV, hA κ, f1, fa, g, if odd then tT κ else oneAV, if odd then s else m, y]
      [hh, h, f1', fa', g', if odd then t else d64 wO.toNat, if odd then s' else -m', if odd then m' - d64 wO.toNat else t + s']
      [HH, H, A1, H + A1, G0, if odd then T else 1, if odd then sl else -mT F, if odd then mT F - 1 else T + sl] :=
    ⟨ghh, gh, Gf1, Gf, Gg, Gu, Gul, Gy, trivial⟩
  obtain ⟨z1, z2⟩ := er_spec oneCfg_ok K0 GZ
  obtain ⟨z3, z4⟩ := ex_spec oneCfg_ok K1 GZ
  have b0 := bd_spec K3 GZ
  have b1 := bd_spec K4 GZ
  have I := idZ b hh h f1' fa' g' (if odd then t else d64 wO.toNat) (if odd then s' else -m') (if odd then m' - d64 wO.toNat else t + s')
    HH H A1 (H + A1) G0 (if odd then T else 1) (if odd then sl else -mT F) (if odd then mT F - 1 else T + sl)
  rw [← z4] at I
  have ew : auxF b r h d = (g', f1', fa') := by cases b <;> rfl
  have eq : trigF b f l = (m', s') := by cases b <;> rfl
  intro q w A G sl'
  have ex := comF_eq b hh h f1' fa' g' (if odd then t else d64 wO.toNat) (if odd then s' else -m') (if odd then m' - d64 wO.toNat else t + s')
  have eq1 : q = (m', s') := eq
  have ew1 : w = (g', f1', fa') := ew
  rw [eq1, ew1, ex]
  obtain ⟨p1, p2⟩ := add_ok z3 z1 ((abs_add_le _ _).trans ((add_le_add b1 b0).trans (by norm_num)))
  refine ⟨_, p2, p1, ?_, bA, bG⟩
  rw [one_pow, mul_one] at z2
  have fin : (HH + (H * (if odd then T else 1) + A1 * (if odd then T else 1) + (H + A1) * (if odd then sl else -mT F) + G0 * (if odd then mT F - 1 else T + sl))) =
      HH + (if odd then A * (T + sl') + G * (mT F - 1) else A * (1 - mT F) + G * (T + sl')) := by
    show _ = HH + (if odd then (H + A1) * (T + sl) + G0 * (mT F - 1) else (H + A1) * (1 - mT F) + G0 * (T + sl))
    cases odd
    · simp only [Bool.false_eq_true, ite_false]; ring
    · simp only [ite_true]; ring
  rw [← fin, ← I, add_sub_add_left_eq_sub]
  exact z2.trans (by push_cast; norm_num)

end Mathri.Special.Fresnel.F64
