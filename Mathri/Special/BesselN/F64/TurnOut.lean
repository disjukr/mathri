/-
The value from the parts, near `x = n`: `y·φ·(R(1 + A) - B·R')` before the last rounding (`outK_ok`).
-/
module

public import Mathri.Special.BesselN.F64.PairRel
public import Mathri.Special.BesselN.F64.TurnFn
import Mathri.Special.BesselN.F64.LomErr
import Mathri.F64.Quick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats
open Mathri.Special.F64 (pmul)

set_option exponentiation.threshold 2000

/-- `R(1 + A) - B·R'`. -/
def otF (b : Bool) (h l D A B : Binary64) : Binary64 × Binary64 :=
  nrmD ((t2s h l).1, (t2s h l).2 + maD b (t2s h l).1 A (-(B * D)))

def otR (b : Bool) (y p : Binary64 × Binary64) (h l D A B : Binary64) : Binary64 × Binary64 := pmul b (nrmD (pmul b y p)) (otF b h l D A B)

private theorem grow_bind {α β : Type} {m : B α} {f : α → B β} (h1 : Grow m) (h2 : ∀ a, Grow (f a)) : Grow (m >>= f) := inferInstance

/-- `Wp.bind` for long programs: the search for instances grows too fast. -/
private theorem wpb {g : ℕ → Binary64} {α β : Type} {m : B α} {f : α → B β} {P : α → Prop} {R : β → Prop} (h : Wp g m P) (k : ∀ a, P a → Wp g (f a) R)
    (hf : ∀ a, Grow (f a) := by intro _; repeat' (first | refine grow_bind inferInstance fun _ => ?_ | infer_instance)) : Wp g (m >>= f) R := Wp.bind h k

private theorem mulN_w {g : ℕ → Binary64} (s : String) (x y : Va) : Wp g (B.mul s x y) fun v => v.neg.at g = -(x.at g * y.at g) := fun n t h =>
  congrArg Neg.neg (mul_w s x y n t h)

theorem outK_w (b : Bool) (v : ℕ → Binary64) (yh yl ph pl h l D A B : Va) :
    Wp v (outK b [yh, yl, ph, pl, h, l, D, A, B]) fun r => r.map (Va.at v) =
      let r := otR b (yh.at v, yl.at v) (ph.at v, pl.at v) (h.at v) (l.at v) (D.at v) (A.at v) (B.at v)
      [r.1 + r.2] := by
  unfold outK
  refine wpb (two_w _ _ _) fun w hw => wpb ((mul_w _ _ _).and (mulN_w _ _ _)) fun m hm => wpb (ma_w _ _ _ _ _) fun c hc => wpb (add_w _ _ _) fun s hs => wpb (nrm_w _ _) fun f hf =>
    wpb (mdd_w _ _ _ _) fun a ha => wpb (nrm_w _ _) fun a' ha' => wpb (mdd_w _ _ _ _) fun r hr => wpb (add_w _ _ _) fun z hz => .ret ?_
  have w1 := congrArg Prod.fst hw; have w2 := congrArg Prod.snd hw
  rw [at_fst] at w1
  rw [at_snd] at w2
  have F : f.at v = otF b (h.at v) (l.at v) (D.at v) (A.at v) (B.at v) := by rw [hf, at_mk, hs, hc, w1, w2, hm.2]; rfl
  have R : r.at v = otR b (yh.at v, yl.at v) (ph.at v, pl.at v) (h.at v) (l.at v) (D.at v) (A.at v) (B.at v) := by rw [hr, ha', ha, F]; rfl
  simp only [List.map_cons, List.map_nil]
  rw [hz, ← at_fst, ← at_snd, R]

private theorem tr1 {r z M : ℝ} (h : |r - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000) (hz : |z| ≤ M) : |r - z| ≤ M / 2 ^ 53 + 1 / 2 ^ 1000 := by linarith only [h, hz]

variable {h l D A B : Binary64} {Vm Am W : ℝ}

private theorem k_real {V X W a z x : ℝ} (s1 : z ≤ 1 / 2 ^ 300) (s3 : 0 ≤ z) (V0 : 0 ≤ V) (X0 : 0 ≤ X) (W0 : 0 ≤ W) (_V1 : V ≤ 2 ^ 10) (a1 : a ≤ 1 / 2 ^ 10)
    (hX : X = V * a) (h : x ≤ (V / 2 ^ 53 + z + ((((1 + 1 / 2 ^ 50) * X + z) / 2 ^ 53 + z + ((1 + 1 / 2 ^ 50) * X + z) + (W + W / 2 ^ 53 + z)) / 2 ^ 53 + z +
      (((1 + 1 / 2 ^ 50) * X + z) / 2 ^ 53 + z + ((1 + 1 / 2 ^ 50) * X + z) + (W + W / 2 ^ 53 + z)))) / 2 ^ 53 + z +
      ((((1 + 1 / 2 ^ 50) * X + z) / 2 ^ 53 + z + ((1 + 1 / 2 ^ 50) * X + z) + (W + W / 2 ^ 53 + z)) / 2 ^ 53 + z) + (((1 + 1 / 2 ^ 50) * X + z) / 2 ^ 53 + z) +
      (V / 2 ^ 53 + z) * a + (W / 2 ^ 53 + z)) : x ≤ (401 / 100 * X + 3001 / 1000 * W) / 2 ^ 53 + V / 2 ^ 105 + 1 / 2 ^ 260 := by
  have := mul_le_mul_of_nonneg_right (a1.trans (by norm_num : _ ≤ (1 : ℝ))) s3
  have : (V / 2 ^ 53 + z) * a ≤ X / 2 ^ 53 + z := by rw [hX]; linarith only [this]
  have s4 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 260 / 2 ^ 40 := by norm_num
  linarith only [h, s1, s3, s4, this, X0, W0, V0]

private theorem nrm_end {p : Binary64 × Binary64} {V X W Y : ℝ} (h : Pb p Y (V + V / 2 ^ 53 + 1 / 2 ^ 1000)
      ((V * (1 + 1 / 2 ^ 50) + (1 + 1 / 2 ^ 48) * (X + W)) / 2 ^ 53 + (X + W) * (1 + 1 / 2 ^ 48) + 1 / 2 ^ 300)
      ((401 / 100 * X + 3001 / 1000 * W) / 2 ^ 53 + V / 2 ^ 105 + 1 / 2 ^ 260)) (V0 : 0 ≤ V) (X0 : 0 ≤ X) (W0 : 0 ≤ W) (V1 : V ≤ 2 ^ 10) (X1 : X ≤ V / 2 ^ 10)
    (W1 : W ≤ 2 ^ 4) (hY : |Y| ≤ V + X + W) :
    Pb (nrmD p) Y ((1 + 1 / 2 ^ 9) * (V + W) + 1 / 2 ^ 200) ((V + 2 * W) / 2 ^ 52 + 1 / 2 ^ 200) ((51 / 10 * X + 401 / 100 * W) / 2 ^ 53 + V / 2 ^ 102 + 1 / 2 ^ 200) := by
  have big : (2 : ℝ) ^ 20 ≤ 2 ^ 900 := by norm_num
  have z1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by norm_num
  have z2 : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 300 := by norm_num
  have z3 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 250 / 2 ^ 50 := by norm_num
  have z4 : (1 : ℝ) / 2 ^ 260 ≤ 1 / 2 ^ 250 / 2 ^ 10 := by norm_num
  have z5 : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 200 / 2 ^ 50 := by norm_num
  have z6 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
  have z7 : (0 : ℝ) < 1 / 2 ^ 200 := by positivity
  generalize (1 : ℝ) / 2 ^ 1000 = z at h z1
  have F := h.nrm2 (S := V + X + W + 1 / 2 ^ 40 * (V + W) + 1 / 2 ^ 250) (by linarith only [V1, z1, z3, z4, z5, z6, z7, big, V0])
    (by linarith only [V1, X1, W1, z1, z3, z4, z5, z6, z7, big, V0]) (by linarith only [hY, X1, W0, V0, z4, z7, z5])
  have z8 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by norm_num
  generalize (1 : ℝ) / 2 ^ 1000 = z' at F z8
  generalize (1 : ℝ) / 2 ^ 990 = y at F z2
  exact F.mono (by linarith only [z8, z3, z5, z7, X1, V0, W0]) (by linarith only [z1, z2, z3, z5, z7, X1, V0, W0]) (by linarith only [z1, z2, z3, z4, z5, z7, X1, V0, W0, X0])

/-- The error is `4·|B·D|` and `5·|V·A|` units of `2^-53`, and terms of the second order. -/
theorem otF_ok (b : Bool) (fh : Fin64 h) (fl : Fin64 l) (fD : Fin64 D) (fA : Fin64 A) (fB : Fin64 B) (hh : |val h| ≤ 2 ^ 10) (hl : |val l| ≤ 2 ^ 11)
    (hV : |val h + val l| ≤ Vm) (V1 : Vm ≤ 2 ^ 10) (hA : |val A| ≤ Am) (A1 : Am ≤ 1 / 2 ^ 10) (hW : |val B * val D| ≤ W) (W1 : W ≤ 2 ^ 4) :
    Pb (otF b h l D A B) ((val h + val l) * (1 + val A) - val B * val D) ((1 + 1 / 2 ^ 9) * (Vm + W) + 1 / 2 ^ 200) ((Vm + 2 * W) / 2 ^ 52 + 1 / 2 ^ 200)
      ((51 / 10 * (Vm * Am) + 401 / 100 * W) / 2 ^ 53 + Vm / 2 ^ 102 + 1 / 2 ^ 200) := by
  have s1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 300 ∧ (0 : ℝ) ≤ 1 / 2 ^ 1000 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨s1, s2, s3⟩ := s1
  have s4 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 / 2 ^ 100 := by norm_num
  have s5 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100 := by norm_num
  have big : (2 : ℝ) ^ 20 ≤ 2 ^ 900 ∧ (2 : ℝ) ^ 20 ≤ 2 ^ 1000 := by constructor <;> norm_num
  have V0 := (abs_nonneg _).trans hV
  have W0 := (abs_nonneg _).trans hW
  have A0 := (abs_nonneg _).trans hA
  have VA := mul_nonneg V0 A0
  have VA1 : Vm * Am ≤ Vm / 2 ^ 10 := by have := mul_le_mul_of_nonneg_left A1 V0; linarith only [this]
  have v := two_err fh fl (hh.trans (le_trans (by norm_num) big.1)) (hl.trans (le_trans (by norm_num) big.1)) hV
  unfold otF
  set t := t2s h l
  obtain ⟨e0, e1⟩ := abs_le.1 v.e
  have vs : val t.1 + val t.2 = val h + val l := by linarith only [e0, e1]
  -- the product
  obtain ⟨f1, -, r1⟩ := op_mul fB fD (hW.trans (W1.trans (le_trans (by norm_num) big.2)))
  have r1 := tr1 r1 hW
  have m1 := tri2 r1 hW
  rw [sub_add_cancel] at m1
  have fn := neg_fin f1
  have vn := val_neg f1
  -- the correction
  have p1 := mul_le' v.h hA
  have p1' : |val t.1 * val A| ≤ (1 + 1 / 2 ^ 50) * (Vm * Am) + 1 / 2 ^ 1000 := p1.trans (by
    have := mul_le_mul_of_nonneg_right (A1.trans (by norm_num : _ ≤ (1 : ℝ))) s3
    linarith only [this, VA])
  have m1' : |val (-(B * D))| ≤ W + W / 2 ^ 53 + 1 / 2 ^ 1000 := by rw [vn, abs_neg]; linarith only [m1]
  obtain ⟨f2, q, r2, r3⟩ := maD_ok b v.fh fA fn p1' m1' (by linarith only [VA1, V1, s1, s4, s5, big.1, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)])
    (by linarith only [W1, s1, s4, s5, big.1, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)])
  have r2 := tr1 r2 p1'
  have m2 := tri2 r2 p1'
  rw [sub_add_cancel] at m2
  have m3 := tri2 m2 m1'
  have r3 := tr1 r3 m3
  have m4 := tri2 r3 m3
  rw [sub_add_cancel] at m4
  set c := maD b t.1 A (-(B * D))
  have m5 := tri2 v.l m4
  obtain ⟨f3, -, r4⟩ := op_add v.fl f2 (m5.trans (by linarith only [V1, VA1, W1, s1, s4, s5, big.2, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)]))
  have r4 := tr1 r4 m5
  have m6 := tri2 r4 m5
  rw [sub_add_cancel] at m6
  have m6' : |val (t.2 + c)| ≤ (Vm * (1 + 1 / 2 ^ 50) + (1 + 1 / 2 ^ 48) * (Vm * Am + W)) / 2 ^ 53 + (Vm * Am + W) * (1 + 1 / 2 ^ 48) + 1 / 2 ^ 300 := by
    linarith only [m6, s1, s3, s2, VA, W0, V0, (by norm_num : (1 : ℝ) / 2 ^ 1000 * 8 ≤ 1 / 2 ^ 300)]
  have E : |val t.1 + val (t.2 + c) - ((val h + val l) * (1 + val A) - val B * val D)| ≤ (401 / 100 * (Vm * Am) + 3001 / 1000 * W) / 2 ^ 53 + Vm / 2 ^ 105 + 1 / 2 ^ 260 := by
    have k := tri3 (tri3 r4 r3 r2) (ng (mul_le' v.l hA)) (show |-(val (B * D) - val B * val D)| ≤ _ from (abs_neg _).le.trans r1)
    rw [vn, show val (t.2 + c) - (val t.2 + val c) + (val c - (q + -val (B * D))) + (q - val t.1 * val A) + -(val t.2 * val A) + -(val (B * D) - val B * val D) =
      val t.1 + val (t.2 + c) - ((val t.1 + val t.2) * (1 + val A) - val B * val D) by ring, vs] at k
    exact k_real s1 s3 V0 VA W0 V1 A1 rfl k
  have m0 : |(val h + val l) * (1 + val A) - val B * val D| ≤ Vm * (1 + Am) + W := by
    have := tri2 (tri2 hV (mul_le' hV hA)) (ng hW)
    rw [show val h + val l + (val h + val l) * val A + -(val B * val D) = (val h + val l) * (1 + val A) - val B * val D by ring] at this
    linarith only [this]
  have g : Pb (t.1, t.2 + c) _ _ _ _ := ⟨v.fh, f3, v.h, m6', E⟩
  exact nrm_end g V0 VA W0 V1 VA1 W1 (m0.trans (by linarith only))

private theorem p_real {S ε e : ℝ} (S0 : 0 ≤ S) (_S1 : S ≤ 2 ^ 11) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 23) (h0 : 0 ≤ e) (_h1 : e ≤ 1 / 2 ^ 30) :
    (ε + 1 / 2 ^ 230) * ((1 + 1 / 2 ^ 9) * S + 1 / 2 ^ 200 + (2 * S / 2 ^ 52 + 1 / 2 ^ 200)) + (1 + 1 / 2 ^ 19 + 1 / 2 ^ 51 + (ε + 1 / 2 ^ 230)) * e +
      1 / 2 ^ 51 * (2 * S / 2 ^ 52 + 1 / 2 ^ 200) + ((1 + 1 / 2 ^ 19) * ((1 + 1 / 2 ^ 9) * S + 1 / 2 ^ 200) / 2 ^ 53 +
        (3 + 1 / 2 ^ 40) * ((1 + 1 / 2 ^ 19) * (2 * S / 2 ^ 52 + 1 / 2 ^ 200) + 1 / 2 ^ 51 * ((1 + 1 / 2 ^ 9) * S + 1 / 2 ^ 200))) / 2 ^ 53 + 1 / 2 ^ 250 ≤
    e * (1 + 1 / 2 ^ 18) + (1 + 1 / 2 ^ 8) * (ε + 1 / 2 ^ 90) * S + 1 / 2 ^ 90 := by
  have a := mul_nonneg e0 S0
  have b := mul_le_mul_of_nonneg_right e1 h0
  norm_num at a b e1 ⊢
  linarith only [a, b, S0, e0, e1, h0]

/-- The product with `P = y·φ`: `V` and `W` as in `otF_ok`. -/
theorem otR_ok {b : Bool} {y p f : Binary64 × Binary64} {Y Φ F ε V W e : ℝ} (hy : Rb y Y (1 / 2 ^ 73) (1 / 2 ^ 280)) (hp : Rb p Φ ε (1 / 2 ^ 280))
    (hf : Pb f F ((1 + 1 / 2 ^ 9) * (V + W) + 1 / 2 ^ 200) ((V + 2 * W) / 2 ^ 52 + 1 / 2 ^ 200) e) (hY : |Y| ≤ 1) (hΦ : |Φ| ≤ 4) (hP : 1 / 2 ^ 40 ≤ |Y * Φ|)
    (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 25) (V0 : 0 ≤ V) (V1 : V ≤ 2 ^ 10) (W0 : 0 ≤ W) (W1 : W ≤ 2 ^ 4) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2 ^ 30) :
    let r := pmul b (nrmD (pmul b y p)) f
    Fin64 r.1 ∧ Fin64 r.2 ∧ |val r.1 + val r.2 - Y * Φ * F| ≤ |Y * Φ| * (e * (1 + 1 / 2 ^ 18) + (1 + 1 / 2 ^ 8) * (ε * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 72) * (V + W) + 1 / 2 ^ 90) := by
  have a := hy.mul b hp hY hΦ le_rfl (by norm_num) (by norm_num) (by norm_num) (by positivity) e0 (by norm_num) (e1.trans (by norm_num)) le_rfl le_rfl (by norm_num) (by norm_num)
  have P4 : |Y * Φ| ≤ 4 := (mul_le' hY hΦ).trans (by norm_num)
  set P := Y * Φ
  obtain ⟨E, hE⟩ : ∃ E, E = (1 / 2 ^ 73 + ε) * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 98 := ⟨_, rfl⟩
  rw [← hE] at a
  have E0 : 0 ≤ E := by rw [hE]; positivity
  have E1 : E ≤ 1 / 2 ^ 23 := by
    rw [hE]; norm_num at e1 ⊢; linarith only [e1]
  have d : 2 ^ 7 * (1 * (1 / 2 ^ 280) + 4 * (1 / 2 ^ 280)) ≤ |P| * (1 / 2 ^ 230) := by
    have := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 230)
    exact le_trans (by norm_num) this
  have P0 := abs_nonneg P
  have a' : Pb _ P (|P| * (1 + 1 / 2 ^ 19)) (|P| * (1 / 2 ^ 51)) (|P| * (E + 1 / 2 ^ 230)) := Pb.mono a (by norm_num at d ⊢; linarith only [d, P0]) (by norm_num at d ⊢; linarith only [d, P0])
    (by linarith only [d])
  have f' := hf.mono le_rfl (show (V + 2 * W) / 2 ^ 52 + 1 / 2 ^ 200 ≤ 2 * (V + W) / 2 ^ 52 + 1 / 2 ^ 200 by linarith only [V0]) le_rfl
  have S0 : 0 ≤ V + W := add_nonneg V0 W0
  have S1 : V + W ≤ 2 ^ 11 := by linarith only [V1, W1]
  set S := V + W
  have H1 : |P| * (1 + 1 / 2 ^ 19) ≤ 5 := by linarith only [P4]
  have H2 : (1 + 1 / 2 ^ 9) * S + 1 / 2 ^ 200 ≤ 2 ^ 12 := by linarith only [S1, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1)]
  have L1 : |P| * (1 / 2 ^ 51) ≤ 1 := by linarith only [P4]
  have L2 : 2 * S / 2 ^ 52 + 1 / 2 ^ 200 ≤ 1 + 1 := by linarith only [S1, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1)]
  have m : ∀ {x y A B M : ℝ}, 0 ≤ x → 0 ≤ y → x ≤ A → y ≤ B → A * B ≤ M → x * y ≤ M := fun hx hy h1 h2 h => (mul_le_mul h1 h2 hy (hx.trans h1)).trans h
  have r := a'.mdd2 b f' (.inl ⟨a'.h.trans (H1.trans (by norm_num)), f'.h.trans (H2.trans (by norm_num))⟩)
    (by rw [abs_mul]; exact m (abs_nonneg _) (abs_nonneg _) (a'.h.trans H1) (f'.h.trans H2) (by norm_num))
    (m (by positivity) (by positivity) H1 H2 (by norm_num)) (m (by positivity) (by positivity) H1 L2 (by norm_num)) (m (by positivity) (by positivity) L1 H2 (by norm_num))
  refine ⟨r.fh, r.fl, r.e.trans ?_⟩
  have k := mul_le_mul_of_nonneg_left (p_real S0 S1 E0 E1 h0 h1) P0
  have z : (1 : ℝ) / 2 ^ 290 ≤ |P| * (1 / 2 ^ 250) := le_trans (by norm_num) (mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 250))
  have q : e * (1 + 1 / 2 ^ 18) + (1 + 1 / 2 ^ 8) * (E + 1 / 2 ^ 90) * S + 1 / 2 ^ 90 ≤ e * (1 + 1 / 2 ^ 18) + (1 + 1 / 2 ^ 8) * (ε * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 72) * S + 1 / 2 ^ 90 := by
    have : E + 1 / 2 ^ 90 ≤ ε * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 72 := by rw [hE]; linarith only
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 8)) S0
    linarith only [this]
  have q' := mul_le_mul_of_nonneg_left q P0
  generalize (1 : ℝ) / 2 ^ 290 = z' at z ⊢
  linarith only [k, z, q']

end Mathri.Special.BesselN.F64
