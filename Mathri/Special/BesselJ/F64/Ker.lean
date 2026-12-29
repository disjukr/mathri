/-
The kernel of the rows of the binary64 Bessel functions `J` and `Y` (docs/besselj.md): a row holds a center `c` and, for the
function `F` near it, `h0 + h1 ≈ F(c)`, `c1h + c1l ≈ F'(c)` and the coefficients `k2, …, k12`. For `z = x - c`

    p + pe = z·c1h,   s + e = h0 + p                      but for Dekker's error without FMA
    l = z²·q(z) + (e + (pe + (z·c1l + h1)))               q of degree 10

and `s + l` stands for `h0 + h1 + z·(c1h + c1l) + z²·q(z)` (`rowT`). `Mathri.IR.SL` bounds the rounding errors by computation
(`kerOK`), for `|z|` below a bound.
-/
module

public import Mathri.Special.F64.PairSum
public import Mathri.Special.F64.SLRun
public import Mathri.Real.PolyBound
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.TwoProd
import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.IR Mathri.Special.F64 Mathri.Poly FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `l`, with FMA. -/
def lOps : List SL.Op := sl% [h1, c1l, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, z, pe, e] {
  z2 := z * z;
  z4 := z2 * z2;
  a5 := fma(z, k11, k10);
  a4 := fma(z, k9, k8);
  a3 := fma(z, k7, k6);
  a2 := fma(z, k5, k4);
  a1 := fma(z, k3, k2);
  b3 := fma(z2, k12, a5);
  b2 := fma(z2, a4, a3);
  b1 := fma(z2, a2, a1);
  d := fma(z4, b3, b2);
  q := fma(z4, d, b1);
  t := fma(z, c1l, h1);
  t2 := pe + t;
  t3 := e + t2;
  l := fma(z2, q, t3); }

/-- `l` without FMA. -/
def lOpsN : List SL.Op := sl% [h1, c1l, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, z, pe, e] {
  z2 := z * z;
  z4 := z2 * z2;
  m5 := z * k11;
  a5 := m5 + k10;
  m4 := z * k9;
  a4 := m4 + k8;
  m3 := z * k7;
  a3 := m3 + k6;
  m2 := z * k5;
  a2 := m2 + k4;
  m1 := z * k3;
  a1 := m1 + k2;
  n3 := z2 * k12;
  b3 := n3 + a5;
  n2 := z2 * a4;
  b2 := n2 + a3;
  n1 := z2 * a2;
  b1 := n1 + a1;
  mm := z4 * b3;
  d := mm + b2;
  mq := z4 * d;
  q := mq + b1;
  mt := z * c1l;
  t := mt + h1;
  t2 := pe + t;
  t3 := e + t2;
  ml := z2 * q;
  l := ml + t3; }

/-- The inputs of `lOps`, the latest first; `w` are the words of the row after its center: `h0, h1, c1h, c1l, k2, …, k12`. -/
def lIn (w : ℕ → Binary64) (z pe e : Binary64) : List Binary64 :=
  [e, pe, z, w 14, w 13, w 12, w 11, w 10, w 9, w 8, w 7, w 6, w 5, w 4, w 3, w 1]

/-- `l` from `pe` and `e`. -/
def lV (b : Bool) (w : ℕ → Binary64) (z pe e : Binary64) : Binary64 :=
  (SL.run (if b then lOps else lOpsN) (lIn w z pe e)).getD 0 (SL.word 0)

/-- `s` and `l`. -/
def kerV (b : Bool) (w : ℕ → Binary64) (z : Binary64) : Binary64 × Binary64 :=
  ((t2s (w 0) (z * w 2)).1, lV b w z (mulE b z (w 2) (z * w 2)) (t2s (w 0) (z * w 2)).2)

/-! ## Its polynomial -/

/-- The value of a word. -/
noncomputable def wv (w : ℕ) : ℝ := val (SL.word w)

/-- `c₁ + z·(k2 + z·(k3 + …))`. -/
noncomputable def rowQ (ws : List ℕ) (z : ℝ) : ℝ :=
  wv (ws.getD 2 0) + wv (ws.getD 3 0) + z * (wv (ws.getD 4 0) + z * (wv (ws.getD 5 0) + z * (wv (ws.getD 6 0) + z * (wv (ws.getD 7 0) +
    z * (wv (ws.getD 8 0) + z * (wv (ws.getD 9 0) + z * (wv (ws.getD 10 0) + z * (wv (ws.getD 11 0) + z * (wv (ws.getD 12 0) +
      z * (wv (ws.getD 13 0) + z * wv (ws.getD 14 0)))))))))))

/-- What `s + l` stands for. -/
noncomputable def rowT (ws : List ℕ) (z : ℝ) : ℝ := wv (ws.getD 0 0) + wv (ws.getD 1 0) + z * rowQ ws z

/-- The words as numbers. -/
def wf (ws : List ℕ) (i : ℕ) : Binary64 := SL.word (ws.getD i 0)

/-- The ideals of `lIn`. -/
noncomputable def lId (ws : List ℕ) (Z P E : ℝ) : List ℝ :=
  [E, P, Z, wv (ws.getD 14 0), wv (ws.getD 13 0), wv (ws.getD 12 0), wv (ws.getD 11 0), wv (ws.getD 10 0), wv (ws.getD 9 0), wv (ws.getD 8 0),
    wv (ws.getD 7 0), wv (ws.getD 6 0), wv (ws.getD 5 0), wv (ws.getD 4 0), wv (ws.getD 3 0), wv (ws.getD 1 0)]

private theorem l_irun (b : Bool) (xs : List Binary64) (E P Z k14 k13 k12 k11 k10 k9 k8 k7 k6 k5 k4 k3 k1 : ℝ) :
    (SL.irun (if b then lOps else lOpsN) xs [E, P, Z, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k1]).getD 0 0 =
      Z * Z * (Z * Z * (Z * Z) * (Z * Z * (Z * Z) * (Z * Z * k14 + (Z * k13 + k12)) + (Z * Z * (Z * k11 + k10) + (Z * k9 + k8))) +
        (Z * Z * (Z * k7 + k6) + (Z * k5 + k4))) + (E + (P + (Z * k3 + k1))) := by
  cases b
  · rw [ite_eq_right Bool.false_ne_true]; rfl
  · rw [ite_eq_left rfl]; rfl

private theorem l_ideal (b : Bool) (ws : List ℕ) (xs : List Binary64) (z P E : ℝ) :
    (SL.irun (if b then lOps else lOpsN) xs (lId ws z P E)).getD 0 0 = rowT ws z - wv (ws.getD 0 0) - z * wv (ws.getD 2 0) + (E + P) := by
  unfold lId
  rw [l_irun, rowT, rowQ]; ring

/-! ## The rounding errors -/

/-- The bounds of `h0 + p`'s error and of `pe` in `l`, from bounds of `|h0|` and `|z·c1h|`, in the power `p` of `ρ`. -/
def eAV (p H P : ℕ) : List SL.AV := [⟨(H + 2 * P) / 2 ^ 53 + 2, 0, 0, p, 1074⟩, ⟨P / 2 ^ 53 + 2, 0, 2 ^ 60, p, 1074⟩]

/-- `k14, …, k2, c1l`. -/
def csts (ws : List ℕ) : Option (List SL.AV) := [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3].mapM fun i => SL.cst (ws.getD i 0)

/-- The bounds of `l`, from those of `z`. -/
def lAV (b : Bool) (za : SL.AV) (ws : List ℕ) : Option SL.AV :=
  match csts ws, SL.cst (ws.getD 1 0), SL.cst (ws.getD 0 0), SL.cst (ws.getD 2 0) with
  | some as, some a1, some h, some c =>
    if h.m ≤ 2 ^ 260 ∧ c.m ≤ 2 ^ 260 then
      forceN (za.m * c.m / 2 ^ 256 + 1) fun P =>
        (SL.absRun oneCfg (if b then lOps else lOpsN) (eAV 0 h.m P ++ za :: (as ++ [a1]))).bind (·.head?)
    else none
  | _, _, _, _ => none

/-- Whether the rounding errors of a row are below `Er·2^-256`, with FMA and without. -/
def kerOK (za : SL.AV) (ws : List ℕ) (Er : ℕ) : Bool :=
  [true, false].all fun b => match lAV b za ws with
    | some l => decide (l.p = 0 ∧ l.e ≤ Er)
    | none => false

/-- The bounds of `l` in units of `|z|`, for `2^-n ≤ |z| ≤ 2^-k`. -/
def lRel (b : Bool) (k n : ℕ) (ws : List ℕ) : Option SL.AV :=
  match csts ws, SL.cst (ws.getD 1 0), SL.cst (ws.getD 0 0), SL.cst (ws.getD 2 0) with
  | some as, some a1, some h, some c =>
    if h.m ≤ 2 ^ 260 ∧ c.m ≤ 2 ^ 260 then
      forceN c.m fun P => forceN (a1.m * 2 ^ n) fun h1 =>
        (SL.absRun ⟨2 ^ (256 - k), n⟩ (if b then lOps else lOpsN)
          (eAV 1 (h.m * 2 ^ n) P ++ ⟨2 ^ 256, 2 ^ 256, 0, 1, 1074⟩ :: (as ++ [⟨h1, 0, 0, 1, 1074⟩]))).bind (·.head?)
    else none
  | _, _, _, _ => none

/-- Whether the rounding errors of a row are below `Er·2^-256·|z|` for `2^-n ≤ |z| ≤ 2^-k`, with FMA and without. -/
def relOK (k n : ℕ) (ws : List ℕ) (Er : ℕ) : Bool :=
  decide (k ≤ 256 ∧ n ≤ 100) && [true, false].all fun b => match lRel b k n ws with
    | some l => decide (l.p = 1 ∧ l.e ≤ Er)
    | none => false

private theorem goods_cst (ρ : ℝ) (ws : List ℕ) : ∀ {is : List ℕ} {as : List SL.AV}, is.mapM (fun i => SL.cst (ws.getD i 0)) = some as →
    SL.Goods ρ as (is.map (wf ws)) (is.map fun i => wv (ws.getD i 0))
  | [], as, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; trivial
  | w :: ws', as, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    exact ⟨SL.cst_good _ ha, goods_cst ρ ws has⟩

private theorem goods_snoc {ρ : ℝ} {a : SL.AV} {x : Binary64} {X : ℝ} (h : a.Good ρ x X) : ∀ {as : List SL.AV} {xs : List Binary64} {Xs : List ℝ},
    SL.Goods ρ as xs Xs → SL.Goods ρ (as ++ [a]) (xs ++ [x]) (Xs ++ [X])
  | [], [], [], _ => ⟨h, trivial⟩
  | _ :: _, _ :: _, _ :: _, g => ⟨g.1, goods_snoc h g.2⟩

private theorem cst_le {w : ℕ} {a : SL.AV} (h : SL.cst w = some a) : Fin64 (SL.word w) ∧ |wv w| * 2 ^ 256 ≤ a.m := by
  have g := SL.cst_good (ρ := 1) w h
  have k := g.2.m
  have p0 : a.p = 0 := by
    unfold SL.cst at h
    split_ifs at h with h1
    · simp only [Option.some.injEq] at h; rw [← h]
    · simp only at h
      split_ifs at h
      simp only [Option.some.injEq] at h; rw [← h]
  rw [p0, pow_zero, mul_one, SL.S_eq] at k
  exact ⟨g.1, k⟩

/-- A product and its error, but for `2^-300`. -/
private theorem mulE_abs (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ 2 ^ 64) (hy : |val y| ≤ 2 ^ 64)
    (hxy : |val x * val y| ≤ 2 ^ 11) :
    Fin64 (mulE b x y (x * y)) ∧ |val (mulE b x y (x * y)) - (val x * val y - val (x * y))| ≤ 1 / 2 ^ 300 := by
  have z64 : (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) := by norm_num
  cases b
  · obtain ⟨-, f, e⟩ := dkP_near fx fy (z64 ▸ hx) (z64 ▸ hy) (hxy.trans (by norm_num))
    exact ⟨f, e⟩
  · show Fin64 (ExecFloat.Binary.fma x y (-(x * y))) ∧ |val (ExecFloat.Binary.fma x y (-(x * y))) - (val x * val y - val (x * y))| ≤ 1 / 2 ^ 300
    obtain ⟨fp, vp⟩ := mul_ok fx fy (hxy.trans (by norm_num))
    have ep := rn_err (val x * val y)
    have ep' := roundAt_err (val x * val y)
    rw [← vp] at ep ep'
    have h0 := abs_nonneg (val x * val y)
    have e1 : val x * val y + val (-(x * y)) = -(val (x * y) - val x * val y) := by rw [val_neg fp]; ring
    have e3 : val x * val y - val (x * y) = val x * val y + val (-(x * y)) := by rw [val_neg fp]; ring
    have f : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) := fma_fin fx fy (neg_fin fp) (by
      rw [e1, abs_neg]
      have : (2 : ℝ) ^ 12 ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [ep, hxy, this, h0])
    refine ⟨f, ?_⟩
    rw [e3]
    by_cases hs : |val x * val y| ≤ 1 / 2 ^ 350
    · have e2 := roundAt_err (val x * val y + val (-(x * y)))
      rw [← fma_val f, u_val] at e2
      rw [u_val] at ep'
      have hη : η ≤ 1 / 2 ^ 350 := by norm_num [η]
      have b1 : |val x * val y + val (-(x * y))| ≤ 1 / 2 ^ 349 := by
        rw [e1, abs_neg]; norm_num at hs hη ep' ⊢; linarith only [hs, hη, ep']
      refine e2.trans ?_
      norm_num at hη b1 ⊢; linarith only [hη, b1]
    · rw [not_le] at hs
      have low : ∀ {a c : ℝ}, |c| ≤ 2 ^ 64 → 1 / 2 ^ 350 < |a * c| → (2 : ℝ) ^ (-420 : ℤ) ≤ |a| := fun {a c} hc h => by
        rw [abs_mul] at h
        have := mul_le_mul_of_nonneg_left hc (abs_nonneg a)
        have h2 : (1 : ℝ) / 2 ^ 350 < |a| * 2 ^ 64 := lt_of_lt_of_le h this
        have h3 : (2 : ℝ) ^ (-420 : ℤ) * 2 ^ 64 ≤ 1 / 2 ^ 350 := by norm_num
        exact (lt_of_mul_lt_mul_right (h3.trans_lt h2) (by positivity)).le
      have g := onGrid_neg (mul_err_onGrid (onGrid_val fx) (onGrid_val fy) (low hy hs) (low hx (by rwa [mul_comm])) (by norm_num))
      rw [neg_sub, ← vp, e3] at g
      rw [fma_exact f g, sub_self, abs_zero]; positivity

private theorem good_p {ρ : ℝ} {m l e p : ℕ} {x : Binary64} {X : ℝ} (fx : Fin64 x) (hm : |X| * 2 ^ 256 ≤ m * ρ ^ p)
    (hl : (l : ℝ) * ρ ^ p ≤ |X| * 2 ^ 256) (he : |val x - X| * 2 ^ 256 ≤ e * ρ ^ p) : (⟨m, l, e, p, 1074⟩ : SL.AV).Good ρ x X :=
  ⟨fx, by rw [SL.S_eq]; exact hm, by rw [SL.S_eq]; exact hl, by rw [SL.S_eq]; exact he, fun h => absurd h (lt_irrefl _)⟩

/-- The rounding errors of a row in units of `ρ^p`. -/
private theorem ker_gen (b : Bool) {cfg : SL.Cfg} {ρ : ℝ} (ok : cfg.Ok ρ) {p : ℕ} (hρ : 1 / 2 ^ 100 ≤ ρ ^ p) {za a1 l : SL.AV} {as rs : List SL.AV}
    {ws : List ℕ} (has : csts ws = some as) {z : Binary64} (hz : za.Good ρ z (val z)) (h1 : |val z| ≤ 1)
    (g1 : a1.Good ρ (wf ws 1) (wv (ws.getD 1 0))) {H P : ℕ} (f0 : Fin64 (SL.word (ws.getD 0 0))) (f2 : Fin64 (SL.word (ws.getD 2 0)))
    (w0 : |wv (ws.getD 0 0)| ≤ 16) (w2 : |wv (ws.getD 2 0)| ≤ 16) (v0 : |wv (ws.getD 0 0)| * 2 ^ 256 ≤ H * ρ ^ p)
    (pP : |val z * wv (ws.getD 2 0)| * 2 ^ 256 ≤ P * ρ ^ p)
    (hrs : SL.absRun cfg (if b then lOps else lOpsN) (eAV p H P ++ za :: (as ++ [a1])) = some (l :: rs)) :
    Fin64 (kerV b (wf ws) z).1 ∧ Fin64 (kerV b (wf ws) z).2 ∧
      |val (kerV b (wf ws) z).1 + val (kerV b (wf ws) z).2 - rowT ws (val z)| * 2 ^ 256 ≤ l.e * ρ ^ l.p := by
  have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
  have t0 : 0 < ρ ^ p := lt_of_lt_of_le (by positivity) hρ
  have t1 : (1 : ℝ) / 2 ^ 40 ≤ ρ ^ p * 2 ^ 60 := by
    refine le_trans (by norm_num) (mul_le_mul_of_nonneg_right hρ (by positivity : (0 : ℝ) ≤ 2 ^ 60))
  have tt : (1 : ℝ) / 2 ^ 1000 * 2 ^ 256 ≤ 1 / 2 * ρ ^ p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hρ (by norm_num)); norm_num
  have p16 : |val z * wv (ws.getD 2 0)| ≤ 16 := by
    rw [abs_mul]; have := mul_le_mul h1 w2 (abs_nonneg _) zero_le_one; rwa [one_mul] at this
  -- the product and its error
  obtain ⟨fp, vp⟩ := mul_ok (x := z) (y := wf ws 2) hz.1 f2 (p16.trans (by norm_num))
  have ep := rn_err (val z * wv (ws.getD 2 0))
  rw [show val z * wv (ws.getD 2 0) = val z * val (wf ws 2) from rfl, ← vp] at ep
  obtain ⟨fe, ee⟩ := mulE_abs b (x := z) (y := wf ws 2) hz.1 f2 (h1.trans (by norm_num)) ((show |val (wf ws 2)| ≤ 16 from w2).trans (by norm_num))
    ((show |val z * val (wf ws 2)| ≤ 16 from p16).trans (by norm_num))
  change |val z * val (wf ws 2)| ≤ 16 at p16
  change |val z * val (wf ws 2)| * 2 ^ 256 ≤ P * ρ ^ p at pP
  change |val (wf ws 0)| * 2 ^ 256 ≤ H * ρ ^ p at v0
  change |val (wf ws 0)| ≤ 16 at w0
  have p17 : |val (z * wf ws 2)| ≤ 17 := by
    have := abs_sub_abs_le_abs_sub (val (z * wf ws 2)) (val z * val (wf ws 2))
    linarith only [this, ep, p16, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2), (by linarith only [p16] : |val z * val (wf ws 2)| / 2 ^ 53 ≤ 1 / 2)]
  obtain ⟨fs, ft, vs, vt⟩ := t2s_spec (a := wf ws 0) (b := z * wf ws 2) f0 fp (w0.trans (by norm_num)) (p17.trans (by norm_num))
  have hη : ∀ v : ℝ, |Formats.BinaryInterchange.Model.roundAt fmt v - v| ≤ |v| / 2 ^ 53 + 1 / 2 ^ 1000 := fun v => by
    have := roundAt_err v
    rw [u_val] at this
    have h : η ≤ 1 / 2 ^ 1000 := by norm_num [η]
    linarith only [this, h]
  have ep2 := hη (val z * val (wf ws 2))
  have es2 := hη (val (wf ws 0) + val (z * wf ws 2))
  rw [← vp] at ep2
  rw [← vs] at es2
  have up : ∀ (n : ℕ) (v x : ℝ), |x| ≤ v / 2 ^ 53 + 1 / 2 ^ 1000 → v * 2 ^ 256 ≤ (n + 1) * ρ ^ p → |x| * 2 ^ 256 ≤ ((n / 2 ^ 53 + 2 : ℕ) : ℝ) * ρ ^ p :=
    fun n v x hx h => by
      have k := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := n) (b := 2 ^ 53) (by positivity)).le
      push_cast at k ⊢
      have := mul_le_mul_of_nonneg_right hx S0.le
      rw [add_mul] at this
      have k' := mul_le_mul_of_nonneg_right k t0.le
      linarith only [h, k', this, tt]
  have hPE : |val z * val (wf ws 2) - val (z * wf ws 2)| * 2 ^ 256 ≤ ((P / 2 ^ 53 + 2 : ℕ) : ℝ) * ρ ^ p := by
    rw [abs_sub_comm]
    exact up P _ _ ep2 (pP.trans (by linarith only [t0]))
  have hp2 : |val (z * wf ws 2)| * 2 ^ 256 ≤ 2 * P * ρ ^ p + ρ ^ p := by
    have a1 := abs_sub_abs_le_abs_sub (val (z * wf ws 2)) (val z * val (wf ws 2))
    have := mul_le_mul_of_nonneg_right (a1.trans ep2) S0.le
    rw [add_mul, sub_mul] at this
    have h0 := abs_nonneg (val z * val (wf ws 2))
    linarith only [this, tt, pP, h0, mul_nonneg h0 S0.le]
  have hE : |val (wf ws 0) + val (z * wf ws 2) - val (t2s (wf ws 0) (z * wf ws 2)).1| * 2 ^ 256 ≤
      (((H + 2 * P) / 2 ^ 53 + 2 : ℕ) : ℝ) * ρ ^ p := by
    rw [abs_sub_comm]
    refine up _ _ _ es2 ?_
    have := mul_le_mul_of_nonneg_right (abs_add_le (val (wf ws 0)) (val (z * wf ws 2))) S0.le
    rw [add_mul] at this
    push_cast
    linarith only [this, hp2, v0]
  have ge : (⟨(H + 2 * P) / 2 ^ 53 + 2, 0, 0, p, 1074⟩ : SL.AV).Good ρ (t2s (wf ws 0) (z * wf ws 2)).2
      (val (wf ws 0) + val (z * wf ws 2) - val (t2s (wf ws 0) (z * wf ws 2)).1) :=
    good_p ft hE (by rw [Nat.cast_zero, zero_mul]; positivity) (by rw [← vt, add_sub_cancel_left, sub_self, abs_zero, zero_mul, Nat.cast_zero, zero_mul])
  have gp : (⟨P / 2 ^ 53 + 2, 0, 2 ^ 60, p, 1074⟩ : SL.AV).Good ρ (mulE b z (wf ws 2) (z * wf ws 2)) (val z * val (wf ws 2) - val (z * wf ws 2)) :=
    good_p fe hPE (by rw [Nat.cast_zero, zero_mul]; positivity)
      (by push_cast; exact (mul_le_mul_of_nonneg_right ee S0.le).trans (le_trans (by norm_num) (t1.trans (le_of_eq (by rw [mul_comm]; norm_num)))))
  have G0 : SL.Goods ρ (eAV p H P ++ za :: (as ++ [a1]))
      (lIn (wf ws) z (mulE b z (wf ws 2) (z * wf ws 2)) (t2s (wf ws 0) (z * wf ws 2)).2)
      (lId ws (val z) (val z * val (wf ws 2) - val (z * wf ws 2))
        (val (wf ws 0) + val (z * wf ws 2) - val (t2s (wf ws 0) (z * wf ws 2)).1)) := ⟨ge, gp, hz, goods_snoc g1 (goods_cst ρ ws has)⟩
  have G := SL.absRun_last ok G0 hrs
  refine ⟨fs, G.1, ?_⟩
  have g := G.2.e
  rw [SL.S_eq, l_ideal] at g
  refine le_trans (le_of_eq ?_) g
  congr 2
  simp only [kerV, lV]
  change _ = _ - (rowT ws (val z) - val (wf ws 0) - val z * val (wf ws 2) + _)
  ring

private theorem head_some {l : SL.AV} : ∀ {rs : List SL.AV}, rs.head? = some l → ∃ r, rs = l :: r
  | [], h => absurd h (by simp)
  | r :: rs, h => ⟨rs, by rw [← Option.some.inj h]⟩

private theorem w16 {w : ℕ} {a : SL.AV} (h : SL.cst w = some a) (hm : a.m ≤ 2 ^ 260) : |wv w| ≤ 16 := by
  have : |wv w| * 2 ^ 256 ≤ 2 ^ 260 := (cst_le h).2.trans (by exact_mod_cast hm)
  exact le_of_mul_le_mul_right (this.trans (le_of_eq (by norm_num))) (by positivity)

/-- **The rounding errors of a row.** -/
theorem ker_close (b : Bool) {za : SL.AV} {ws : List ℕ} {Er : ℕ} (h : kerOK za ws Er = true) {z : Binary64} (hz : za.Good 1 z (val z))
    (h1 : |val z| ≤ 1) : Fin64 (kerV b (wf ws) z).1 ∧ Fin64 (kerV b (wf ws) z).2 ∧
      |val (kerV b (wf ws) z).1 + val (kerV b (wf ws) z).2 - rowT ws (val z)| ≤ Er / 2 ^ 256 := by
  have hb : (match lAV b za ws with
    | some l => decide (l.p = 0 ∧ l.e ≤ Er)
    | none => false) = true := by
    simp only [kerOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    cases b
    · exact h.2
    · exact h.1
  split at hb
  swap; · exact absurd hb Bool.false_ne_true
  rename_i l hl
  obtain ⟨l0, l1⟩ := of_decide_eq_true hb
  unfold lAV at hl
  split at hl
  swap; · exact absurd hl (by simp)
  rename_i as a1 a0 c has ha1 h0 hc
  by_cases hm : a0.m ≤ 2 ^ 260 ∧ c.m ≤ 2 ^ 260
  swap; · rw [ite_eq_right hm] at hl; exact absurd hl (by simp)
  rw [ite_eq_left hm, forceN_eq, Option.bind_eq_some_iff] at hl
  obtain ⟨rs, hrs, hhd⟩ := hl
  obtain ⟨rs, rfl⟩ := head_some hhd
  have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
  have zm : |val z| * 2 ^ 256 ≤ za.m * 1 ^ za.p := by have := hz.2.m; rwa [SL.S_eq] at this
  rw [one_pow, mul_one] at zm
  have v2 := (cst_le hc).2
  have g := ker_gen b oneCfg_ok (p := 0) (by norm_num) has hz h1 (SL.cst_good _ ha1) (cst_le h0).1 (cst_le hc).1 (w16 h0 hm.1) (w16 hc hm.2)
    (by rw [pow_zero, mul_one]; exact (cst_le h0).2) (by
      have a := mul_le_mul zm v2 (by positivity) (Nat.cast_nonneg _)
      have k := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := za.m * c.m) (b := 2 ^ 256) (by positivity)).le
      push_cast at k ⊢
      rw [abs_mul, pow_zero, mul_one]
      refine le_of_mul_le_mul_right ?_ S0
      linarith only [a, k]) hrs
  rw [l0, pow_zero, mul_one] at g
  refine ⟨g.1, g.2.1, ?_⟩
  rw [le_div_iff₀ S0]
  exact g.2.2.trans (by exact_mod_cast l1)

/-- **The rounding errors next to a zero**, relative to `|z|`. -/
theorem ker_rel (b : Bool) {k n : ℕ} {ws : List ℕ} {Er : ℕ} (h : relOK k n ws Er = true) {z : Binary64} (fz : Fin64 z)
    (z1 : |val z| ≤ 1 / 2 ^ k) (z2 : 1 / 2 ^ n ≤ |val z|) : Fin64 (kerV b (wf ws) z).1 ∧ Fin64 (kerV b (wf ws) z).2 ∧
      |val (kerV b (wf ws) z).1 + val (kerV b (wf ws) z).2 - rowT ws (val z)| ≤ |val z| * (Er / 2 ^ 256) := by
  simp only [relOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hn⟩, h⟩ := h
  have hb : (match lRel b k n ws with
    | some l => decide (l.p = 1 ∧ l.e ≤ Er)
    | none => false) = true := by
    cases b
    · exact h.2
    · exact h.1
  split at hb
  swap; · exact absurd hb Bool.false_ne_true
  rename_i l hl
  obtain ⟨l0, l1⟩ := of_decide_eq_true hb
  unfold lRel at hl
  split at hl
  swap; · exact absurd hl (by simp)
  rename_i as a1 a0 c has ha1 h0 hc
  by_cases hm : a0.m ≤ 2 ^ 260 ∧ c.m ≤ 2 ^ 260
  swap; · rw [ite_eq_right hm] at hl; exact absurd hl (by simp)
  rw [ite_eq_left hm, forceN_eq, forceN_eq, Option.bind_eq_some_iff] at hl
  obtain ⟨rs, hrs, hhd⟩ := hl
  obtain ⟨rs, rfl⟩ := head_some hhd
  have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
  have k1 : (1 : ℝ) / 2 ^ k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hz1 := z1.trans k1
  have low : 1 ≤ |val z| * 2 ^ n := by rwa [div_le_iff₀ (by positivity)] at z2
  have lift : ∀ {x : ℝ} {m : ℕ}, x ≤ m → x ≤ ((m * 2 ^ n : ℕ) : ℝ) * |val z| ^ 1 := fun {x m} hx => by
    refine hx.trans ?_
    have := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) m)
    push_cast; rw [pow_one]; linarith only [this]
  have ok : (⟨2 ^ (256 - k), n⟩ : SL.Cfg).Ok |val z| := by
    refine ⟨abs_nonneg _, hz1, ?_, .inr low⟩
    rw [SL.S_eq]
    have e : (2 : ℝ) ^ 256 = 2 ^ k * 2 ^ (256 - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
    have := mul_le_mul_of_nonneg_right z1 S0.le
    refine this.trans (le_of_eq ?_)
    push_cast; rw [e]; field_simp
  have g := ker_gen b ok (p := 1) (by
      rw [pow_one]
      refine le_trans ?_ z2
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) has
    (za := ⟨2 ^ 256, 2 ^ 256, 0, 1, 1074⟩) (good_p fz (by rw [pow_one, mul_comm, Nat.cast_pow, Nat.cast_two]) (by rw [pow_one, mul_comm, Nat.cast_pow, Nat.cast_two])
      (by rw [sub_self, abs_zero, zero_mul, Nat.cast_zero, zero_mul])) hz1
    (good_p (cst_le ha1).1 (lift (cst_le ha1).2) (by rw [Nat.cast_zero, zero_mul]; positivity)
      (by rw [show val (wf ws 1) - wv (ws.getD 1 0) = 0 from sub_self _, abs_zero, zero_mul, Nat.cast_zero, zero_mul]))
    (cst_le h0).1 (cst_le hc).1 (w16 h0 hm.1) (w16 hc hm.2) (lift (cst_le h0).2) (by
      have := mul_le_mul_of_nonneg_left (cst_le hc).2 (abs_nonneg (val z))
      rw [abs_mul, pow_one]; linarith only [this]) hrs
  rw [l0, pow_one] at g
  refine ⟨g.1, g.2.1, ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ S0]
  have := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 l1) (abs_nonneg (val z))
  linarith only [this, g.2.2]

end Mathri.Special.BesselJ.F64
