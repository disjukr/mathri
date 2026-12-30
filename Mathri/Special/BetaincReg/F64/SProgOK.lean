/-
What the check `sTBox` of `Mathri.Special.BetaincReg.F64.SProg` proves of the program's `S`: `sTBox_spec`.
-/
module

public import Mathri.Special.BetaincReg.F64.SProg
import Mathri.Special.BetaincReg.F64.MidProgOK
import Mathri.Special.BetaincReg.UniSpec
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Tab.SZ

variable {b : Bx}

private theorem scG_hp {f g : ℝ → ℝ → ℝ → ℝ} {V Q : HP} (hV : IsH b f V) (hQ : IsH b g Q) : ∀ p : Bool × List ℤ,
    IsH b (fun u v s => scG Alg.re (f u v s) (g u v s) p) (scG (Alg.hp b) V Q p)
  | (true, l) => hp_mul hV (tabN_hp hQ (r := fun a _ _ _ => Alg.re.c a) hp_c l 6)
  | (false, l) => hp_sm 2 (tabN_hp hQ (r := fun a _ _ _ => Alg.re.c a) hp_c l 6)

private theorem tt_hp {f g h : ℝ → ℝ → ℝ → ℝ} {V Q C : HP} (hV : IsH b f V) (hQ : IsH b g Q) (hC : IsH b h C) (l : List (List (Bool × List ℤ))) :
    IsH b (fun u v s => tab Alg.re (h u v s) (tab Alg.re v (scG Alg.re (f u v s) (g u v s))) l) (tab (Alg.hp b) C (tab (Alg.hp b) (hy b) (scG (Alg.hp b) V Q)) l) :=
  tab_hp hC (r := fun l u v s => tab Alg.re v (scG Alg.re (f u v s) (g u v s)) l)
    (tab_hp (hy_ok (b := b)) (r := fun p u v s => scG Alg.re (f u v s) (g u v s) p) (scG_hp hV hQ)) l

private theorem spG_hp : IsH b (fun w m c => spG Alg.re w m c) (spG (Alg.hp b) (hx b) (hy b) (hz b)) := by
  simp only [spG, hp_fo, re_fo]
  have hV := hp_sm 13 (hx_ok (b := b))
  have hC := hp_add (hp_sm 32 (hz_ok (b := b))) (hp_c (-1))
  have hQ := hp_mul hV hV
  generalize sZ = l
  exact tt_hp hV hQ hC l

private theorem scG_re {V : ℝ} {p : Bool × List (BitVec 64)} (hl : p.2.length ≤ 7) (h : ∀ w ∈ p.2, ivOK w = true) :
    scG Alg.re V (V * V) (p.1, p.2.map iv) = 2 ^ 143 * scR (V / 2) p := by
  have e : tabN Alg.re (V * V) 4 Alg.re.c 6 (p.2.map iv) = 4 ^ 6 * 2 ^ 130 * hR (V / 2 * (V / 2)) wR p.2 := by
    rw [tabN_re _ (by norm_num) _ _ 6 (by simpa using hl), hR_map,
      hR_smul (V * V / (4 : ℕ)) (2 ^ 130) (r' := wR) (r := fun a => Alg.re.c (iv a)) fun w hw => ivOK_spec (h w hw)]
    rw [show V * V / ((4 : ℕ) : ℝ) = V / 2 * (V / 2) by push_cast; ring]; push_cast; ring
  obtain ⟨t, l⟩ := p
  cases t
  · simp only [scG, scR, e, Bool.false_eq_true, ite_false, re_sm]; push_cast; ring
  · simp only [scG, scR, e, ite_true, re_mul]; ring

/-- `spG` is `spR`. -/
theorem spG_re (ok : spOK = true) (w m c : ℝ) : spG Alg.re w m c = 2 ^ 143 * spR (32 * c - 1) m (13 * w / 2) := by
  simp only [spOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨e1, h1⟩ := ok
  simp only [spG, re_fo, re_add, re_mul, re_sm, re_c, ← e1]
  rw [hR_tab, hR_map, spR, show ((32 : ℤ) : ℝ) * c + ((-1 : ℤ) : ℝ) = 32 * c - 1 by push_cast; ring]
  refine hR_smul _ _ fun r hr => ?_
  rw [hR_tab, hR_map]
  refine hR_smul _ _ fun p hp => ?_
  rw [scG_re (h1 r hr p hp).1 (h1 r hr p hp).2]
  push_cast; rfl

theorem sTBox_spec (ok : spOK = true) {S : List (List (List ℤ))} {e T : ℕ} {b : Bx} (h : sTBox S e T b = true) (hB : 0 < b.B) {w m c : ℝ}
    (hw : b.X.In w) (hm : b.Y.In m) (hc : b.Z.In c) : |sT S c w m - spR (32 * c - 1) m (13 * w / 2)| ≤ 1 / 2 ^ e := by
  simp only [sTBox, forceH_eq, Bool.and_eq_true, Alg.sub] at h
  have kd := hp_sm (2 ^ e : ℕ) (hp_add (hp_sm (2 ^ 43 : ℕ) (t3_hp (b := b) S)) (hp_sm (-1) (spG_hp (b := b))))
  have b1 := hnS_spec (hp_add (hp_c (2 ^ 143 : ℕ)) kd) h.1 hB hw hm hc
  have b2 := hnS_spec (hp_add (hp_c (2 ^ 143 : ℕ)) (hp_sm (-1) kd)) h.2 hB hw hm hc
  simp only [re_add, re_sm, re_c, spG_re ok] at b1 b2
  push_cast at b1 b2
  unfold sT
  generalize t3 Alg.re c w m S = f at *
  generalize spR (32 * c - 1) m (13 * w / 2) = g at *
  have p : (0 : ℝ) < 2 ^ e := by positivity
  rw [le_div_iff₀ p, show |f / 2 ^ 100 - g| * (2 : ℝ) ^ e = |(f / 2 ^ 100 - g) * 2 ^ e| by rw [abs_mul, abs_of_pos p], abs_le]
  constructor
  · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ 143) ?_ (by norm_num); linarith only [b1]
  · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ 143) ?_ (by norm_num); linarith only [b2]

end Mathri.Special.BetaincReg.F64
