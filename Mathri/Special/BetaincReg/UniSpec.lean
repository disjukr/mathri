/-
What the checks of `Mathri.Special.BetaincReg.UniCheck` prove of the real functions `yR`, `gR`, `sR` of the tables: `y_spec`,
`s_spec`, `e_spec`.
-/
module

public import Mathri.Special.BetaincReg.UniCheck
import Mathri.Special.BetaincReg.Cert.Uni
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BetaincReg

noncomputable def yR (w m : ℝ) : ℝ := t2 Alg.re w m yT / 2 ^ 60
noncomputable def gR (c m : ℝ) : ℝ := t2 Alg.re c m gT / 2 ^ 50
noncomputable def sR (c w m : ℝ) : ℝ := t3 Alg.re c w m sT / 2 ^ 80

theorem re_c (z : ℤ) : Alg.re.c z = z := rfl
theorem re_sm (z : ℤ) (x : ℝ) : Alg.re.sm z x = z * x := rfl
theorem re_add (x y : ℝ) : Alg.re.add x y = x + y := rfl
theorem re_mul (x y : ℝ) : Alg.re.mul x y = x * y := rfl
theorem re_fo {β : Type} (x : ℝ) (k : ℝ → β) : Alg.re.fo x k = k x := rfl

/-- Closes `IsH` of a computation from those of its arguments. -/
macro "hp_go" : tactic => `(tactic| repeat' first
  | with_reducible assumption | with_reducible apply hp_add | with_reducible apply hp_mul | with_reducible apply hp_sm
  | with_reducible exact hp_c _)

section
variable {b : Bx} {w m c g y y' s s' h h' q q' : ℝ → ℝ → ℝ → ℝ} {W M C G Y Y' S S' H H' Q Q' : HP}

theorem yChk_ok (σ : ℤ) (hw : IsH b w W) (hm : IsH b m M) (hy : IsH b y Y) (hy' : IsH b y' Y') :
    IsH b (fun u v t => yChk Alg.re σ (w u v t) (m u v t) (y u v t) (y' u v t)) (yChk (Alg.hp b) σ W M Y Y') := by
  simp only [yChk, hp_fo, re_fo, Alg.sub, mP, l1P]
  hp_go

theorem sChk_ok (σ : ℤ) (hw : IsH b w W) (hm : IsH b m M) (hc : IsH b c C) (hg : IsH b g G) (hy : IsH b y Y) (hs : IsH b s S)
    (hs' : IsH b s' S') :
    IsH b (fun u v t => sChk Alg.re σ (w u v t) (m u v t) (c u v t) (g u v t) (y u v t) (s u v t) (s' u v t))
      (sChk (Alg.hp b) σ W M C G Y S S') := by
  simp only [sChk, hp_fo, re_fo, Alg.sub, mP, l1P]
  hp_go

theorem eChk_ok (σ : ℤ) (hc : IsH b c C) (hm : IsH b m M) (hy : IsH b y Y) (hs : IsH b s S) (hs' : IsH b s' S') (hh : IsH b h H)
    (hh' : IsH b h' H') (hq : IsH b q Q) (hq' : IsH b q' Q') :
    IsH b (fun u v t => eChk Alg.re σ (c u v t) (m u v t) (y u v t) (s u v t) (s' u v t) (h u v t) (h' u v t) (q u v t) (q' u v t))
      (eChk (Alg.hp b) σ C M Y S S' H H' Q Q') := by
  simp only [eChk, hp_fo, re_fo, Alg.sub]
  hp_go

theorem fChk_ok (hm : IsH b m M) (hh : IsH b h H) (hq : IsH b q Q) :
    IsH b (fun u v t => fChk Alg.re (m u v t) (h u v t) (q u v t)) (fChk (Alg.hp b) M H Q) := by
  simp only [fChk, Alg.sub]
  hp_go
end

section
variable {b : Bx} {c m : ℝ → ℝ → ℝ → ℝ} {C M : DH}

/-- `A'` computes on packed polynomials what `A` does on numbers. -/
private structure AH (b : Bx) (A : Alg ℝ) (A' : Alg DH) : Prop where
  c (z : ℤ) : IsD b (fun _ _ _ => A.c z) (A'.c z)
  sm (z : ℤ) {f : ℝ → ℝ → ℝ → ℝ} {H : DH} (hH : IsD b f H) : IsD b (fun x y t => A.sm z (f x y t)) (A'.sm z H)
  add {f g : ℝ → ℝ → ℝ → ℝ} {G H : DH} (hG : IsD b f G) (hH : IsD b g H) : IsD b (fun x y t => A.add (f x y t) (g x y t)) (A'.add G H)
  mul {f g : ℝ → ℝ → ℝ → ℝ} {G H : DH} (hG : IsD b f G) (hH : IsD b g H) : IsD b (fun x y t => A.mul (f x y t) (g x y t)) (A'.mul G H)

private theorem ah (b : Bx) : AH b Alg.re (Alg.du b) :=
  ⟨du_c, fun z _ _ h => du_sm z h, fun h k => du_add h k, fun h k => du_mul h k⟩

variable {A : Alg ℝ} {A' : Alg DH}

private theorem eE_gen (h : AH b A A') (hc : IsD b c C) (hm : IsD b m M) (n : ℕ) :
    IsD b (fun u v t => eE A (c u v t) (m u v t) n) (eE A' C M n) :=
  h.add (h.c 2) (h.sm (2 * n - 1) (h.mul hc (h.add (h.c 1) hm)))
private theorem dsub_gen (h : AH b A A') {f g : ℝ → ℝ → ℝ → ℝ} {G H : DH} (hG : IsD b f G) (hH : IsD b g H) :
    IsD b (fun u v t => A.sub (f u v t) (g u v t)) (A'.sub G H) := h.add hG (h.sm (-1) hH)
private theorem e1m_gen (h : AH b A A') (hc : IsD b c C) (hm : IsD b m M) (n : ℕ) :
    IsD b (fun u v t => e1m A (c u v t) (m u v t) n) (e1m A' C M n) :=
  dsub_gen h (h.c 2) (h.sm n (h.mul hc (dsub_gen h (h.c 1) hm)))
private theorem e2m_gen (h : AH b A A') (hc : IsD b c C) (hm : IsD b m M) (n : ℕ) :
    IsD b (fun u v t => e2m A (c u v t) (m u v t) n) (e2m A' C M n) :=
  h.add (h.c 2) (h.sm n (h.mul hc (h.add (h.c 1) hm)))
private theorem eb_gen (h : AH b A A') (hc : IsD b c C) (hm : IsD b m M) (n : ℕ) :
    IsD b (fun u v t => eb A (c u v t) (m u v t) n) (eb A' C M n) :=
  h.add (h.mul (h.mul (e2m_gen h hc hm n) (eE_gen h hc hm n)) (h.add (h.c 2) (h.mul hc (h.add (h.c (3 + 5 * n)) (h.sm (1 + 3 * n) hm)))))
    (h.sm n (h.mul (h.mul hc (eE_gen h hc hm (n + 1))) (h.add (h.mul (h.add (h.c 3) hm) (eE_gen h hc hm n))
      (h.mul (h.add (h.c 1) hm) (e1m_gen h hc hm n)))))
private theorem ea_gen (h : AH b A A') (hc : IsD b c C) (hm : IsD b m M) (n : ℕ) :
    IsD b (fun u v t => ea A (c u v t) (m u v t) n) (ea A' C M n) :=
  h.sm (n + 1) (h.mul (h.mul (h.mul hc (e2m_gen h hc hm n)) (h.add (h.c 4) (h.sm n (h.mul (h.mul hc (h.add (h.c 1) hm))
    (dsub_gen h (h.c 1) hm))))) (e1m_gen h hc hm (n + 1)))

private theorem eE_ok (hc : IsD b c C) (hm : IsD b m M) (n : ℕ) :
    IsD b (fun u v t => eE Alg.re (c u v t) (m u v t) n) (eE (Alg.du b) C M n) := eE_gen (ah b) hc hm n
private theorem eb_ok (hc : IsD b c C) (hm : IsD b m M) (n : ℕ) :
    IsD b (fun u v t => eb Alg.re (c u v t) (m u v t) n) (eb (Alg.du b) C M n) := eb_gen (ah b) hc hm n
private theorem ea_ok (hc : IsD b c C) (hm : IsD b m M) (n : ℕ) :
    IsD b (fun u v t => ea Alg.re (c u v t) (m u v t) n) (ea (Alg.du b) C M n) := ea_gen (ah b) hc hm n

/-- The scaled `p_n`, `p_(n+1)`, `q_n`, `q_(n+1)`. -/
noncomputable def eR (c m : ℝ) (n : ℕ) : ℝ × ℝ × ℝ × ℝ := edge Alg.re c m n fun a b c d => (a, b, c, d)

private theorem eR_k {β : Type} (c m : ℝ) (n : ℕ) (k : ℝ → ℝ → ℝ → ℝ → β) :
    edge Alg.re c m n k = k (eR c m n).1 (eR c m n).2.1 (eR c m n).2.2.1 (eR c m n).2.2.2 := by
  induction n generalizing β with
  | zero => rfl
  | succ n ih => rw [eR, edge, ih, edge, ih]; rfl

theorem eR_zero (c m : ℝ) : eR c m 0 = (0, (3 + m) * (eE Alg.re c m 0 * eE Alg.re c m 1), 1, eb Alg.re c m 0) := by
  simp [eR, edge, re_fo, re_c, re_add, re_mul]

theorem eR_succ (c m : ℝ) (n : ℕ) : eR c m (n + 1) = ((eR c m n).2.1,
    eb Alg.re c m (n + 1) * (eR c m n).2.1 + ea Alg.re c m n * (eE Alg.re c m (n + 2) * eE Alg.re c m n) * (eR c m n).1,
    (eR c m n).2.2.2,
    eb Alg.re c m (n + 1) * (eR c m n).2.2.2 + ea Alg.re c m n * (eE Alg.re c m (n + 2) * eE Alg.re c m n) * (eR c m n).2.2.1) := by
  rw [eR, edge, eR_k]; rfl

theorem edge_ok {β : Type} (hc : IsD b c C) (hm : IsD b m M) : ∀ (n : ℕ) (k : DH → DH → DH → DH → β), ∃ P0 P1 Q0 Q1,
    edge (Alg.du b) C M n k = k P0 P1 Q0 Q1 ∧ IsD b (fun u v t => (eR (c u v t) (m u v t) n).1) P0 ∧
      IsD b (fun u v t => (eR (c u v t) (m u v t) n).2.1) P1 ∧ IsD b (fun u v t => (eR (c u v t) (m u v t) n).2.2.1) Q0 ∧
      IsD b (fun u v t => (eR (c u v t) (m u v t) n).2.2.2) Q1
  | 0, k => by
    refine ⟨_, _, _, _, by rw [edge, du_fo, du_fo], (du_c 0).congr fun u v t => by simp [eR_zero, re_c], ?_,
      (du_c 1).congr fun u v t => by simp [eR_zero, re_c], (eb_ok hc hm 0).congr fun u v t => by simp [eR_zero]⟩
    exact (du_mul (du_add (du_c 3) hm) (du_mul (eE_ok hc hm 0) (eE_ok hc hm 1))).congr fun u v t => by
      simp [eR_zero, re_c, re_add, re_mul]
  | n + 1, k => by
    rw [edge]
    obtain ⟨P0, P1, Q0, Q1, e, h1, h2, h3, h4⟩ := edge_ok hc hm n (β := β) _
    rw [e]
    simp only [du_fo]
    have hz := du_mul (ea_ok hc hm n) (du_mul (eE_ok hc hm (n + 2)) (eE_ok hc hm n))
    refine ⟨_, _, _, _, rfl, h2.congr fun u v t => by rw [eR_succ], ?_, h4.congr fun u v t => by rw [eR_succ], ?_⟩
    · exact (du_add (du_mul (eb_ok hc hm (n + 1)) h2) (du_mul hz h1)).congr fun u v t => by rw [eR_succ]; rfl
    · exact (du_add (du_mul (eb_ok hc hm (n + 1)) h4) (du_mul hz h3)).congr fun u v t => by rw [eR_succ]; rfl
end

private theorem abs_of_two {R T : ℝ} {k : ℝ} (hk : 0 < k) (h1 : 0 ≤ T + 1 * k * R) (h2 : 0 ≤ T + -1 * k * R) : |R| ≤ T / k := by
  have e : |R| * k = |R * k| := by rw [abs_mul, abs_of_pos hk]
  rw [le_div_iff₀ hk, e, abs_le]; constructor <;> linarith only [h1, h2]

private theorem yb {T : ℕ} {b : Bx} (h : yBox T b = true) (hB : 0 < b.B) {w m z : ℝ} (hw : b.X.In w) (hm : b.Y.In m) (hz : b.Z.In z) :
    ∃ y', HasDerivAt (fun w => yR w m) y' w ∧ |(yR w m - w * y') * ((1 - w * m) * (1 - w * w)) - yR w m ^ 3| ≤ yR w m ^ 3 / 2 ^ 30 ∧
      0 < yR w m := by
  simp only [yBox, forceD_eq, Bool.and_eq_true] at h
  obtain ⟨⟨a1, a2⟩, a3⟩ := h
  have w1 := dx_ok (b := b)
  have m1 := dy_ok (b := b)
  obtain ⟨y', y1, y2, y3⟩ := t2_ok w1 m1 yT
  obtain ⟨-, w2, -, -⟩ := w1
  obtain ⟨-, m2, -, -⟩ := m1
  have b1 := hnn_spec (yChk_ok 1 w2 m2 y1 y2) a1 hB hw hm hz
  have b2 := hnn_spec (yChk_ok (-1) w2 m2 y1 y2) a2 hB hw hm hz
  have b3 := hnn_spec (hadd_ok y1 (hc_ok (-1))) a3 hB hw hm hz
  simp only [yChk, re_fo, Alg.sub, mP, l1P, re_add, re_mul, re_sm, re_c] at b1 b2
  push_cast at b1 b2 b3
  refine ⟨y' w m z / 2 ^ 60, (y3 w m z).div_const _, ?_, ?_⟩
  · have := abs_of_two (R := ((yR w m - w * (y' w m z / 2 ^ 60)) * ((1 - w * m) * (1 - w * w)) - yR w m ^ 3)) (T := yR w m ^ 3)
      (k := 2 ^ 30) (by norm_num) ?_ ?_
    · exact this
    · refine nonneg_of_mul_nonneg_right (a := (2 : ℝ) ^ 180) (le_of_le_of_eq b1 ?_) (by norm_num)
      unfold yR; ring
    · refine nonneg_of_mul_nonneg_right (a := (2 : ℝ) ^ 180) (le_of_le_of_eq b2 ?_) (by norm_num)
      unfold yR; ring
  · exact div_pos (by linarith only [b3]) (by norm_num)

private theorem sb {T : ℕ} {b : Bx} (h : sBox T b = true) (hB : 0 < b.B) {w m c : ℝ} (hw : b.X.In w) (hm : b.Y.In m) (hc : b.Z.In c) :
    ∃ s', HasDerivAt (fun w => sR c w m) s' w ∧
      |2 * gR c m * (1 - w * m) - 2 * yR w m + (4 * (w * sR c w m) - c * ((1 - w * m) * (1 - w * w) * s'))| ≤
        9 * (2 * gR c m * (1 - w * m)) / 2 ^ 30 := by
  simp only [sBox, forceD_eq, Bool.and_eq_true] at h
  obtain ⟨a1, a2⟩ := h
  have w1 := dx_ok (b := b)
  have m1 := dy_ok (b := b)
  have c1 := dz_ok (b := b)
  obtain ⟨-, y1, -, -⟩ := t2_ok w1 m1 yT
  obtain ⟨-, g1, -, -⟩ := t2_ok c1 m1 gT
  obtain ⟨s', s1, s2, s3⟩ := t3_ok c1 w1 m1 sT
  obtain ⟨-, w2, -, -⟩ := w1
  obtain ⟨-, m2, -, -⟩ := m1
  obtain ⟨-, c2, -, -⟩ := c1
  have b1 := hnn_spec (sChk_ok 1 w2 m2 c2 g1 y1 s1 s2) a1 hB hw hm hc
  have b2 := hnn_spec (sChk_ok (-1) w2 m2 c2 g1 y1 s1 s2) a2 hB hw hm hc
  simp only [sChk, re_fo, Alg.sub, mP, l1P, re_add, re_mul, re_sm, re_c] at b1 b2
  push_cast at b1 b2
  refine ⟨s' w m c / 2 ^ 80, (s3 w m c).div_const _, ?_⟩
  refine abs_of_two (by norm_num) ?_ ?_
  · refine nonneg_of_mul_nonneg_right (a := (2 : ℝ) ^ 80) (le_of_le_of_eq b1 ?_) (by norm_num)
    unfold yR gR sR; ring
  · refine nonneg_of_mul_nonneg_right (a := (2 : ℝ) ^ 80) (le_of_le_of_eq b2 ?_) (by norm_num)
    unfold yR gR sR; ring

private theorem in_w {w : ℝ} (h0 : w ≤ 0) (h1 : -(1 / 3) < w) : iw.In w :=
  Iv.in_down (by decide) (by decide) (by simpa [iw] using h0) (by simp only [iw]; push_cast; linarith only [h1])
private theorem in_m {m : ℝ} (h0 : -1 < m) (h1 : m < 1) : ip.In m ∨ im.In m := by
  rcases le_total 0 m with h | h
  · exact .inl (Iv.in_up (by decide) (by decide) (by simpa [ip] using h) (by simpa [ip] using h1))
  · exact .inr (Iv.in_down (by decide) (by decide) (by simpa [im] using h) (by simpa [im] using h0))
private theorem in_z : iz.In 0 := by simpa [iz] using Iv.in_pt 0 (q := 1) one_pos

theorem y_spec {w m : ℝ} (hw0 : w ≤ 0) (hw : -(1 / 3) ≤ w) (hm0 : -1 < m) (hm : m < 1) :
    ∃ y', HasDerivAt (fun w => yR w m) y' w ∧ |(yR w m - w * y') * ((1 - w * m) * (1 - w * w)) - yR w m ^ 3| ≤ yR w m ^ 3 / 2 ^ 30 ∧
      0 < yR w m := by
  have hW : iy.In w := Iv.in_down (by decide) (by decide) (by simpa [iy] using hw0) (by simp only [iy]; push_cast; linarith only [hw])
  rcases in_m hm0 hm with h | h
  · exact yb ky1 (by decide) hW h in_z
  · exact yb ky2 (by decide) hW h in_z

theorem s_spec {w m c : ℝ} (hw0 : w ≤ 0) (hw : -(1 / 3) < w) (hm0 : -1 < m) (hm : m < 1) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 4) :
    ∃ s', HasDerivAt (fun w => sR c w m) s' w ∧
      |2 * gR c m * (1 - w * m) - 2 * yR w m + (4 * (w * sR c w m) - c * ((1 - w * m) * (1 - w * w) * s'))| ≤
        9 * (2 * gR c m * (1 - w * m)) / 2 ^ 30 := by
  have hW := in_w hw0 hw
  rcases le_or_gt c (1 / 8) with h | h
  · have hC : ic1.In c := Iv.in_up (by decide) (by decide) (by simpa [ic1] using hc0) (by simp only [ic1]; push_cast; linarith only [h])
    rcases in_m hm0 hm with h | h
    · exact sb ks1 (by decide) hW h hC
    · exact sb ks2 (by decide) hW h hC
  · have hC : ic2.In c := Iv.in_down (by decide) (by decide) (by simp only [ic2]; push_cast; linarith only [hc])
      (by simp only [ic2]; push_cast; linarith only [h])
    rcases in_m hm0 hm with h | h
    · exact sb ks3 (by decide) hW h hC
    · exact sb ks4 (by decide) hW h hC

/-- At `w = -1/3`, with `P = (eR c m 7).2.1`, `Q = (eR c m 7).2.2.2`. -/
theorem e_spec {c m : ℝ} (hm0 : -1 < m) (hm : m < 1) (hc0 : 0 < c) (hc : c ≤ 1 / 4) :
    ∃ h' q' s', HasDerivAt (fun c => gR c m * (eR c m 7).2.1) h' c ∧ HasDerivAt (fun c => (eR c m 7).2.2.2) q' c ∧
      HasDerivAt (fun c => sR c (-1 / 3) m) s' c ∧
      (∀ h q s y : ℝ, h = gR c m * (eR c m 7).2.1 → q = (eR c m 7).2.2.2 → s = sR c (-1 / 3) m → y = yR (-1 / 3) m →
        |18 * y ^ 2 * c ^ 2 * (h' * q - h * q' - s' * q ^ 2) + (4 + 9 * c * y ^ 2) * (h * q - s * q ^ 2) - 6 * y * q ^ 2| ≤
          (4 + 9 * c * y ^ 2) * (3 * (3 + m)) * q ^ 2 / 2 ^ 30 ∧ 107 * (3 + m) * q ≤ 300 * h) := by
  have h := ke
  simp only [eBox, forceD_eq] at h
  set b : Bx := ⟨900, 72, 100, ⟨1, 0, 4, 1⟩, ⟨-1, 1, 1, 1⟩, ⟨-1, 0, 3, 0⟩⟩ with hb
  have hC : b.X.In c := Iv.in_down (by decide) (by decide) (by simp only [hb]; push_cast; linarith only [hc])
    (by simp only [hb]; push_cast; linarith only [hc0])
  have hM : b.Y.In m := Iv.in_up (by decide) (by decide) (by simp only [hb]; push_cast; linarith only [hm0])
    (by simp only [hb]; push_cast; linarith only [hm])
  have hZ : b.Z.In (-1 / 3) := by have := Iv.in_pt (-1) (q := 3) (by decide); push_cast at this; exact this
  have c1 := dx_ok (b := b)
  have m1 := dy_ok (b := b)
  have w1 := dz_ok (b := b)
  obtain ⟨-, y1, -, -⟩ := t2_ok w1 m1 yT
  have g0 := t2_ok c1 m1 gT
  obtain ⟨s', s1, s2, s3⟩ := t3_ok c1 w1 m1 sT
  obtain ⟨P0, P, Q0, Q, e, -, hp, -, hq⟩ := edge_ok c1 m1 7 (β := Bool) _
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨a1, a2⟩, a3⟩ := h
  obtain ⟨h', h1, h2, h3⟩ := du_mul g0 hp
  obtain ⟨q', q1, q2, q3⟩ := hq
  obtain ⟨-, m2, -, -⟩ := m1
  obtain ⟨-, c2, -, -⟩ := c1
  have hB : 0 < b.B := by decide
  have b1 := hnn_spec (eChk_ok 1 c2 m2 y1 s1 s2 h1 h2 q1 q2) a1 hB hC hM hZ
  have b2 := hnn_spec (eChk_ok (-1) c2 m2 y1 s1 s2 h1 h2 q1 q2) a2 hB hC hM hZ
  have b3 := hnn_spec (fChk_ok m2 h1 q1) a3 hB hC hM hZ
  simp only [eChk, fChk, re_fo, Alg.sub, re_add, re_mul, re_sm, re_c] at b1 b2 b3
  push_cast at b1 b2 b3
  refine ⟨h' c m (-1 / 3) / 2 ^ 50, q' c m (-1 / 3), s' c m (-1 / 3) / 2 ^ 80, ?_, q3 _ _ _, (s3 _ _ _).div_const _, ?_⟩
  · refine ((h3 c m (-1 / 3)).div_const _).congr_of_eventuallyEq (.of_forall fun c => ?_)
    simp only [gR, re_mul]; ring
  · rintro h q s y rfl rfl rfl rfl
    constructor
    · refine abs_of_two (by norm_num) ?_ ?_
      · refine nonneg_of_mul_nonneg_right (a := (2 : ℝ) ^ 170) (le_of_le_of_eq b1 ?_) (by norm_num)
        unfold yR gR sR; ring
      · refine nonneg_of_mul_nonneg_right (a := (2 : ℝ) ^ 170) (le_of_le_of_eq b2 ?_) (by norm_num)
        unfold yR gR sR; ring
    · refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := (2 : ℝ) ^ 50) (le_of_le_of_eq b3 ?_) (by norm_num))
      unfold gR; ring

/-- `P` and `Q` are differentiable in `c`. -/
theorem eR_diff (m : ℝ) (n : ℕ) : Differentiable ℝ (fun c => (eR c m n).2.1) ∧ Differentiable ℝ (fun c => (eR c m n).2.2.2) := by
  obtain ⟨_, _, _, _, _, _, ⟨p', _, _, h1⟩, _, ⟨q', _, _, h2⟩⟩ :=
    edge_ok (b := ⟨1, 1, 1, iz, iz, iz⟩) dx_ok dy_ok n fun _ _ _ _ => ()
  exact ⟨fun c => (h1 c m 0).differentiableAt, fun c => (h2 c m 0).differentiableAt⟩

theorem gR_diff (m : ℝ) : Differentiable ℝ (fun c => gR c m) := by
  obtain ⟨_, _, _, h⟩ := t2_ok (b := ⟨1, 1, 1, iz, iz, iz⟩) dx_ok dy_ok gT
  exact fun c => ((h c m 0).div_const _).differentiableAt

theorem sR_diff (w m : ℝ) : Differentiable ℝ (fun c => sR c w m) ∧ ∀ c, Differentiable ℝ (fun w => sR c w m) := by
  constructor
  · obtain ⟨_, _, _, h⟩ := t3_ok (b := ⟨1, 1, 1, iz, iz, iz⟩) dx_ok dz_ok dy_ok sT
    exact fun c => ((h c m w).div_const _).differentiableAt
  · intro c
    obtain ⟨_, _, _, h⟩ := t3_ok (b := ⟨1, 1, 1, iz, iz, iz⟩) dz_ok dx_ok dy_ok sT
    exact fun w => ((h w m c).div_const _).differentiableAt

end Mathri.Special.BetaincReg
