/-
The computed `P` and `Q` against those of `Mathri.Special.BesselN.osc_trial` (`pq_ok`): the errors of the cells (`OscCert`), of the
evaluation (`p2_ok`) and of the arguments (`ev2_lip`).
-/
module

public import Mathri.Special.BesselN.F32.OscArg
public import Mathri.Special.BesselN.F32.OscRel
public import Mathri.Special.BesselN.F32.OscPoly
public import Mathri.Special.BesselN.OscCert
import Mathri.Special.BesselN.F32.OscCert
import Mathri.Special.BesselN.F32.RowsErr
import Mathri.Special.BesselN.F32.RowsCell

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 Mathri.Special.RiemannZeta
open FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The words -/

theorem row_ok {T : List (BitVec 64)} (hT : T.length = 256) {r : BitVec 32} {q : ℕ} (hq : q < 16) (hr : r.toNat = 16 * q) {a k : ℕ}
    (h : a + k ≤ 16) : rowF T r a k = fls (((cw T q).drop a).take k) := by
  refine List.ext_getElem ?_ fun j h1 h2 => ?_
  · simp [rowF, fls, cw]; omega
  · have hj : j < k := by simpa [rowF] using h1
    simp only [rowF, fls, cw, List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
    rw [rwF, hT, BitVec.toNat_add, hr, BitVec.toNat_ofNat, show (16 * q + (a + j) % 2 ^ 32) % 2 ^ 32 % 256 = 16 * q + (a + j) by omega]

/-! ## The evaluation -/

theorem p2_ok (fma : Bool) {T : List (BitVec 64)} (hT : T.length = 256) {r : BitVec 32} {q : ℕ} (hq : q < 16) (hr : r.toNat = 16 * q)
    (hc : ∀ r ∈ rows4 (cw T q), (∀ c ∈ fls r, Fin64 c) ∧ absF (fls r) ≤ 2) {t s : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1)
    (fs : Fin64 s) (hs : |val s| ≤ 1) :
    Fin64 (p2F fma T r t s) ∧ |val (p2F fma T r t s) - tv (val t) (val s) (rows4 (cw T q))| ≤ 1 / 2 ^ 42 := by
  have e : ∀ {a k m : ℕ}, a + m ≤ 16 → k ≤ 3 → m ≤ 2 ^ k → (((cw T q).drop a).take m) ∈ rows4 (cw T q) →
      Fin64 (est .nearest fma (pw5 s) k (rowF T r a m)) ∧
        |val (est .nearest fma (pw5 s) k (rowF T r a m)) - pvF (fls (((cw T q).drop a).take m)) (val s)| ≤ 1 / 2 ^ 45 ∧
        |pvF (fls (((cw T q).drop a).take m)) (val s)| ≤ 2 := fun {a k m} h1 h2 h3 h4 => by
    obtain ⟨c1, c2⟩ := hc _ h4
    rw [row_ok hT hq hr h1]
    obtain ⟨f, d⟩ := est5 fma fs hs (k := k) (by omega) c1 (by simp [fls]; omega) (c2.trans (by norm_num))
    refine ⟨f, d.trans ?_, (pvF_le hs).trans c2⟩
    have k3 : (k : ℝ) ≤ 3 := by exact_mod_cast h2
    have : (k : ℝ) / 2 ^ 48 * absF (fls (((cw T q).drop a).take m)) ≤ 3 / 2 ^ 48 * 2 :=
      mul_le_mul (by gcongr) c2 (absF_nonneg _) (by positivity)
    exact (add_le_add_left this _).trans (by norm_num)
  obtain ⟨f0, d0, b0⟩ := e (a := 0) (k := 3) (m := 5) (by norm_num) le_rfl (by norm_num) (by simp [rows4])
  obtain ⟨f1, d1, b1⟩ := e (a := 5) (k := 3) (m := 5) (by norm_num) le_rfl (by norm_num) (by simp [rows4])
  obtain ⟨f2, d2, b2⟩ := e (a := 10) (k := 2) (m := 4) (by norm_num) (by norm_num) (by norm_num) (by simp [rows4])
  obtain ⟨f3, d3, b3⟩ := e (a := 14) (k := 1) (m := 2) (by norm_num) (by norm_num) (by norm_num) (by simp [rows4])
  have tv4 : tv (val t) (val s) (rows4 (cw T q)) = pvF (fls (((cw T q).drop 0).take 5)) (val s) + val t * (pvF (fls (((cw T q).drop 5).take 5)) (val s) +
      val t * (pvF (fls (((cw T q).drop 10).take 4)) (val s) + val t * pvF (fls (((cw T q).drop 14).take 2)) (val s))) := by
    rw [rows4, List.drop_zero, tv, tv, tv, tv, tv, mul_zero, add_zero]
  rw [tv4]
  generalize pvF _ _ = p0 at *
  generalize pvF _ _ = p1 at *
  generalize pvF _ _ = p2 at *
  generalize pvF _ _ = p3 at *
  unfold p2F
  generalize est _ _ _ 3 (rowF T r 0 5) = v0 at *
  generalize est _ _ _ 3 (rowF T r 5 5) = v1 at *
  generalize est _ _ _ 2 (rowF T r 10 4) = v2 at *
  generalize est _ _ _ 1 (rowF T r 14 2) = v3 at *
  have ab : ∀ {v : Binary64} {p : ℝ}, |val v - p| ≤ 1 / 2 ^ 45 → |p| ≤ 2 → |val v| ≤ 3 := fun {v p} h1 h2 => by
    have := abs_sub_abs_le_abs_sub (val v) p
    norm_num at h1; linarith only [h1, h2, this]
  have A : absF [v0, v1, v2, v3] ≤ 12 := by
    simp only [absF, List.foldr]
    linarith only [ab d0 b0, ab d1 b1, ab d2 b2, ab d3 b3]
  obtain ⟨f, d⟩ := est5 fma ft ht (k := 2) (by norm_num) (cs := [v0, v1, v2, v3]) (by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> assumption) (by simp) (A.trans (by norm_num))
  refine ⟨f, ?_⟩
  have h2 : |pvF [v0, v1, v2, v3] (val t) - (p0 + val t * (p1 + val t * (p2 + val t * p3)))| ≤ 4 / 2 ^ 45 := by
    have m : ∀ {x e : ℝ}, |x| ≤ e → |val t * x| ≤ e := fun h => by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans h
    have e3 := m d3
    have e2 := m ((abs_add_le _ _).trans (add_le_add d2 e3))
    have e1 := m ((abs_add_le _ _).trans (add_le_add d1 e2))
    have e0 := (abs_add_le _ _).trans (add_le_add d0 e1)
    rw [show pvF [v0, v1, v2, v3] (val t) - (p0 + val t * (p1 + val t * (p2 + val t * p3))) =
      val v0 - p0 + val t * (val v1 - p1 + val t * (val v2 - p2 + val t * (val v3 - p3))) by simp only [pvF, List.foldr]; ring]
    exact e0.trans (by norm_num)
  have t1 := abs_sub_le (val (est .nearest fma (pw5 t) 2 [v0, v1, v2, v3])) (pvF [v0, v1, v2, v3] (val t))
    (p0 + val t * (p1 + val t * (p2 + val t * p3)))
  push_cast at d
  have := mul_le_mul_of_nonneg_left A (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 48)
  norm_num at d h2 this ⊢; linarith only [d, h2, t1, this]

/-! ## The arguments -/

/-- `Σ |c_ij|` and `Σ (i + j)·|c_ij|`. -/
def ls : List (List ℤ) → ℕ
  | [] => 0
  | r :: M => l1 r + ls M

def dls : List (List ℤ) → ℕ
  | [] => 0
  | r :: M => dl r + (ls M + dls M)

theorem ev2_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : ∀ M : List (List ℤ), |ev2 a b M| ≤ ls M
  | [] => by simp [ev2, ls]
  | r :: M => by
    have h := ev2_le ha hb M
    rw [ev2, ls, Nat.cast_add, ev1_ev]
    refine (abs_add_le _ _).trans (add_le_add (ev_le_l1 r hb) ?_)
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans h

theorem ev2_lip {a b a' b' d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (ha' : |a'| ≤ 1) (hb' : |b'| ≤ 1) (h1 : |a - a'| ≤ d) (h2 : |b - b'| ≤ d) :
    ∀ M : List (List ℤ), |ev2 a b M - ev2 a' b' M| ≤ d * dls M
  | [] => by simp [ev2, dls]
  | r :: M => by
    have h := ev2_lip ha hb ha' hb' h1 h2 M
    have h3 := (dl_spec r hb hb').trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
    have h4 := mul_le_mul h1 (ev2_le ha hb M) (abs_nonneg _) ((abs_nonneg _).trans h1)
    rw [← abs_mul] at h4
    have h5 : |a' * (ev2 a b M - ev2 a' b' M)| ≤ d * dls M := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans h
    rw [ev2, ev2, ev1_ev, ev1_ev, dls, Nat.cast_add, Nat.cast_add,
      show ev r b + a * ev2 a b M - (ev r b' + a' * ev2 a' b' M) = ev r b - ev r b' + (a - a') * ev2 a b M + a' * (ev2 a b M - ev2 a' b' M) by ring]
    have t1 := abs_add_le (ev r b - ev r b' + (a - a') * ev2 a b M) (a' * (ev2 a b M - ev2 a' b' M))
    have t2 := abs_add_le (ev r b - ev r b') ((a - a') * ev2 a b M)
    linarith only [h3, h4, h5, t1, t2]

private theorem rowF0 : ∀ (r : List ℤ) (e : ℕ), Mathri.Special.BesselN.rowF (fun e => (e : ℤ) ^ 0) e r = r
  | [], _ => rfl
  | m :: r, e => by rw [Mathri.Special.BesselN.rowF, rowF0 r, pow_zero, one_mul]

private theorem matF0 : ∀ (M : List (List ℤ)) (e : ℕ), matF (fun e => (e : ℤ) ^ 0) e M = M
  | [], _ => rfl
  | r :: M, e => by rw [matF, rowF0, matF0 M]

/-- The polynomial of a matrix. -/
theorem pe0 (M : List (List ℤ)) (u g : ℝ) : pe 0 (polM 8 (1000 / 101) 0 M) u g = ev2 (8 * u) (1000 / 101 * g) M / 2 ^ 50 := by
  have := polM_pe 8 (1000 / 101) 0 u g M 0
  rw [matF0, pow_zero, one_mul] at this
  push_cast at this
  rw [eq_div_iff (by positivity), mul_comm]; exact this

private theorem dls_le : dls PZ ≤ 2 ^ 53 ∧ dls QZ ≤ 2 ^ 53 := by decide +kernel

private theorem lens : OscData.NP.length = 256 ∧ OscData.NQ.length = 256 := by decide +kernel

private theorem wOI : Fin64 (f64w 0x403fffffffffffff) ∧ val (f64w 0x403fffffffffffff) = 32 * (1 - 1 / 2 ^ 53) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x403fffffffffffff) (q := 32 * (1 - 1 / 2 ^ 53)) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; push_cast; ring⟩

private theorem wOJ : Fin64 (f64w 0x4043cd4e930288df) ∧ |val (f64w 0x4043cd4e930288df) - 4000 / 101| ≤ 1 / 2 ^ 48 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4043cd4e930288df) (q := 0x13cd4e930288df / 2 ^ 47) (by decide +kernel)
  exact ⟨f, by rw [f64w, v, abs_le]; constructor <;> norm_num⟩

/-- **`P` and `Q`** at the computed `u` and `g`. -/
theorem pq_ok (fma : Bool) {u g : Binary64} {U G : ℝ} (fu : Fin64 u) (fg : Fin64 g) (hu : Rl (val u) U 4) (hg : Rl (val g) G 16)
    (U0 : 0 < U) (U1 : U ≤ 1 / 8) (u1 : val u ≤ 1 / 8) (G0 : 0 < G) (G1 : G ≤ 101 / 1000 * (1 - 1 / 2 ^ 10)) :
    let a := cuF fma u
    let b := cgF fma g
    let P := p2F fma OscData.NP (ixF a b) (plF a) (plF b)
    let Q := p2F fma OscData.NQ (ixF a b) (plF a) (plF b)
    Fin64 P ∧ Fin64 Q ∧ ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ |val P - pe 0 (polM 8 (1000 / 101) 0 PZ) U G| ≤ p + 1 / 2 ^ 41 ∧
      |val Q - pe 0 (polM 8 (1000 / 101) 0 QZ) U G| ≤ q + 1 / 2 ^ 41 ∧
      √(p ^ 2 + q ^ 2) + 329 / 100 * (6824248 / 2 ^ 50) * (U + G / 3) ≤ 5051 / 10 ^ 12 := by
  intro a b P Q
  have uu := hu.pos U0 (by norm_num)
  have gg := hg.pos G0 (by norm_num)
  have hu' := hu
  have hg' := hg
  rw [Rl, abs_of_pos U0] at hu'
  rw [Rl, abs_of_pos G0] at hg'
  have v0 : 0 ≤ val u := (mul_nonneg U0.le (by norm_num)).trans uu.1
  have g0 : 0 ≤ val g := (mul_nonneg G0.le (by norm_num)).trans gg.1
  obtain ⟨j1, j2⟩ := abs_le.1 wOJ.2
  have gJ : |val g * val (f64w 0x4043cd4e930288df) - 4000 / 101 * G| ≤ 8 / 10 ^ 15 := by
    have e : val g * val (f64w 0x4043cd4e930288df) - 4000 / 101 * G =
      val g * (val (f64w 0x4043cd4e930288df) - 4000 / 101) + 4000 / 101 * (val g - G) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg g0, abs_of_pos (by norm_num : (0 : ℝ) < 4000 / 101)]
    have h1 : val g ≤ 1 / 8 := by norm_num at gg G1 ⊢; linarith only [gg.2, G1]
    have m1 := mul_le_mul h1 wOJ.2 (abs_nonneg _) (by norm_num)
    norm_num at m1 hg' G1 ⊢; linarith only [m1, hg', G1]
  obtain ⟨k1, k2⟩ := abs_le.1 gJ
  obtain ⟨i, i4, wi, fa, ha, ea⟩ := cell_ok fma (v := u) (c := f64w 0x403fffffffffffff) fu wOI.1 (by rw [wOI.2]; positivity) (by
    rw [wOI.2]; norm_num; linarith only [u1])
  obtain ⟨j, j4, wj, fb, hb, eb⟩ := cell_ok fma (v := g) (c := f64w 0x4043cd4e930288df) fg wOJ.1
    (mul_nonneg g0 (by norm_num at j1 ⊢; linarith only [j1])) (by norm_num at k2 G1 ⊢; linarith only [k2, G1])
  change Fin64 (plF a) at fa
  change Fin64 (plF b) at fb
  change |val (plF a)| ≤ 1 at ha
  change |val (plF b)| ≤ 1 at hb
  change |(_ + (1 + val (plF a)) / 2) / 4 - _| ≤ _ at ea
  change |(_ + (1 + val (plF b)) / 2) / 4 - _| ≤ _ at eb
  have hr := ix_ok (a := a) (b := b) i4 j4 wi wj
  have hq : 4 * i + j < 16 := by omega
  obtain ⟨p1, p2⟩ := oCellOK_spec (OscCert.cellP i i4 j j4)
  obtain ⟨q1, q2⟩ := oCellOK_spec (OscCert.cellQ i i4 j j4)
  have p2 := p2 _ _ ha hb
  have q2 := q2 _ _ ha hb
  obtain ⟨fP, dP⟩ := p2_ok fma lens.1 hq hr p1 fa ha fb hb
  obtain ⟨fQ, dQ⟩ := p2_ok fma lens.2 hq hr q1 fa ha fb hb
  change |val P - _| ≤ _ at dP
  change |val Q - _| ≤ _ at dQ
  refine ⟨fP, fQ, (OscData.eP.getD (4 * i + j) 0 : ℕ) / 2 ^ 50, (OscData.eQ.getD (4 * i + j) 0 : ℕ) / 2 ^ 50, by positivity, by positivity, ?_⟩
  rw [wOI.2] at ea
  rw [Int.cast_natCast, Int.cast_natCast] at p2 q2
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have i3 : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 i4
  have j3 : (j : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 j4
  set A : ℝ := (i + (1 + val (plF a)) / 2) / 4 with hA
  set B : ℝ := (j + (1 + val (plF b)) / 2) / 4 with hB
  have dA : |A - 8 * U| ≤ 1 / 2 ^ 48 := by
    rw [abs_le] at ea hu' ⊢
    norm_num at ea hu' U1 ⊢
    constructor <;> linarith only [ea.1, ea.2, hu'.1, hu'.2, U1, U0]
  have dB : |B - 1000 / 101 * G| ≤ 1 / 2 ^ 48 := by
    rw [abs_le] at eb ⊢
    norm_num at eb k1 k2 ⊢
    constructor <;> linarith only [eb.1, eb.2, k1, k2]
  have A1 : |A| ≤ 1 := abs_le.2 ⟨by rw [hA]; linarith only [a1, i0], by rw [hA]; linarith only [a2, i3]⟩
  have B1 : |B| ≤ 1 := abs_le.2 ⟨by rw [hB]; linarith only [b1, j0], by rw [hB]; linarith only [b2, j3]⟩
  have A2 : |8 * U| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith only [U1]
  have B2 : |1000 / 101 * G| ≤ 1 := by rw [abs_of_pos (by positivity)]; norm_num at G1; linarith only [G1]
  have lP := ev2_lip A1 B1 A2 B2 dA dB PZ
  have lQ := ev2_lip A1 B1 A2 B2 dA dB QZ
  have sP : ((dls PZ : ℕ) : ℝ) ≤ (2 ^ 53 : ℕ) := by exact_mod_cast dls_le.1
  have sQ : ((dls QZ : ℕ) : ℝ) ≤ (2 ^ 53 : ℕ) := by exact_mod_cast dls_le.2
  rw [pe0, pe0]
  have sum := sumOK_spec (OscCert.sums i i4 j j4) (x := U - 1 / 2 ^ 51) (y := G - 1 / 2 ^ 51)
    (by rw [abs_le] at dA; norm_num at dA ⊢; linarith only [dA.1, dA.2, hA, a2])
    (by rw [abs_le] at dB; norm_num at dB ⊢; linarith only [dB.1, dB.2, hB, b2])
  have fin : ∀ {v w z y e : ℝ}, |v - w| ≤ 1 / 2 ^ 42 → |w - z / 2 ^ 50| ≤ e → |z - y| ≤ 1 / 2 ^ 48 * 2 ^ 53 → |v - y / 2 ^ 50| ≤ e + 1 / 2 ^ 41 :=
    fun {v w z y e} h1 h2 h3 => by
      rw [abs_le] at h1 h2 h3 ⊢
      norm_num at h1 h2 h3 ⊢
      constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  refine ⟨fin dP p2 (lP.trans (mul_le_mul_of_nonneg_left (sP.trans (by norm_num)) (by positivity))),
    fin dQ q2 (lQ.trans (mul_le_mul_of_nonneg_left (sQ.trans (by norm_num)) (by positivity))), ?_⟩
  generalize ((OscData.eP.getD (4 * i + j) 0 : ℕ) : ℝ) = p at *
  generalize ((OscData.eQ.getD (4 * i + j) 0 : ℕ) : ℝ) = q at *
  rw [show (p / 2 ^ 50) ^ 2 + (q / 2 ^ 50) ^ 2 = (p ^ 2 + q ^ 2) / (2 ^ 50) ^ 2 by ring, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq (by positivity)]
  push_cast at sum
  norm_num at sum ⊢; linarith only [sum]

end Mathri.Special.BesselN.F32
