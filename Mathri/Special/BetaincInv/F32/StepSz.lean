/-
The sizes in the step of the inverse: what its inputs are (`StepIn`), what the run-time check says of them (`size`, `crude`).
-/
module

public import Mathri.Special.BetaincInv.F32.StepF
public import Mathri.Special.BetaincInv.F32.Eval
public import Mathri.F64.Abs
import Mathri.Special.F64.CallD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange St

/-- What the step needs of its inputs, before any window. -/
structure StepIn (U G H M Sg : Binary64) (u g h m s : ℝ) : Prop where
  fU : Fin64 U
  U : |val U - u| ≤ min (24 / 25 / 2 ^ 26) (1 / 2 ^ 25 / g) + 1 / 2 ^ 25 * |u|
  fG : Fin64 G
  G : |val G - g| ≤ 1 / 2 ^ 23 * g
  g0 : 1 / 2 ^ 160 ≤ g
  g1 : g ≤ 2 ^ 130
  fH : Fin64 H
  H : |val H - h| ≤ 1 / 2 ^ 23 * g + (g + |h|) / 2 ^ 48
  h1 : |h| ≤ 2 ^ 131
  fM : Fin64 M
  M : |val M - m| ≤ m / 2 ^ 48
  m0 : 0 ≤ m
  m1 : m ≤ 2 ^ 130
  fS : Fin64 Sg
  Sg : |val Sg - s| ≤ 1 / 2 ^ 48
  s1 : |s| ≤ 1

section
variable {U G H M Sg : Binary64} {u g h m s S : ℝ} {S0 υ γ η μ : ℚ}

/-- In a scale. -/
theorem StepIn.scale (I : StepIn U G H M Sg u g h m s) (hS : Scale S S0) (hU : |val U| ≤ υ * S) (hg : g * S ≤ γ) (hh : |h| * S ≤ η) (hm : m * S ^ 2 ≤ μ) :
    StIn S S0 υ γ η μ U G H M Sg g h m s := by
  have p := hS.pos
  have q : 0 < g := lt_of_lt_of_le (by positivity) I.g0
  have e1 : S ^ (-1 : ℤ) = 1 / S := by rw [zpow_neg_one, one_div]
  have e2 : S ^ (-2 : ℤ) = 1 / S ^ 2 := by rw [zpow_neg, one_div]; norm_cast
  have a1 : g ≤ γ * (1 / S) := by rw [mul_one_div, le_div_iff₀ p]; exact hg
  have a2 : |h| ≤ η * (1 / S) := by rw [mul_one_div, le_div_iff₀ p]; exact hh
  have a3 : m ≤ μ * (1 / S ^ 2) := by rw [mul_one_div, le_div_iff₀ (by positivity)]; exact hm
  have a4 : 1 ≤ S0 * (1 / S) := by rw [mul_one_div, one_le_div p]; exact hS.hi
  refine ⟨hS, ⟨I.fU, by simpa using hU, by simp⟩, ⟨I.fG, ?_, ?_⟩, ⟨I.fH, ?_, ?_⟩, ⟨I.fM, ?_, ?_⟩, ⟨I.fS, ?_, ?_⟩⟩
  · change |g| ≤ γ * S ^ (-1 : ℤ); rw [e1, abs_of_pos q]; exact a1
  · change _ ≤ ((γ / 2 ^ 23 : ℚ) : ℝ) * S ^ (-1 : ℤ)
    rw [e1]; push_cast; refine I.G.trans ?_; generalize 1 / S = j at *; norm_num; linarith only [a1]
  · change |h| ≤ η * S ^ (-1 : ℤ); rw [e1]; exact a2
  · change _ ≤ ((γ / 2 ^ 23 + (γ + η) / 2 ^ 48 : ℚ) : ℝ) * S ^ (-1 : ℤ)
    rw [e1]; push_cast; refine I.H.trans ?_
    generalize 1 / S = j at *; norm_num; linarith only [a1, a2]
  · change |m| ≤ μ * S ^ (-2 : ℤ); rw [e2, abs_of_nonneg I.m0]; exact a3
  · change _ ≤ ((μ / 2 ^ 48 : ℚ) : ℝ) * S ^ (-2 : ℤ)
    rw [e2]; push_cast; refine I.M.trans ?_; generalize 1 / S ^ 2 = j at *; norm_num; linarith only [a3]
  · change |s| ≤ S0 * S ^ (-1 : ℤ); rw [e1]; exact I.s1.trans a4
  · change _ ≤ ((S0 / 2 ^ 48 : ℚ) : ℝ) * S ^ (-1 : ℤ)
    rw [e1]; push_cast; refine I.Sg.trans ?_; generalize 1 / S = j at *; norm_num; linarith only [a4]

/-- The factor of the correction, and the relative size of the reversion. -/
theorem q_near {γ η μ ω d : ℝ} (hS : Scale S S0) (hh : |h| * S ≤ η) (hg : |g| * S ≤ γ) (hm : |m| * S ^ 2 ≤ μ) (hd : |d| ≤ ω * S)
    (w : ℝ) (hw : w = h * d + r3 g h m * d ^ 2 / 2) : |1 - w + w ^ 2| ≤ 1 + (η * ω + (η ^ 2 + γ * η + μ) * ω ^ 2 / 2) + (η * ω + (η ^ 2 + γ * η + μ) * ω ^ 2 / 2) ^ 2 := by
  have p := hS.pos
  have o0 : (0 : ℝ) ≤ ω := by
    by_contra c; have := mul_neg_of_neg_of_pos (not_le.1 c) p; linarith only [this, hd, abs_nonneg d]
  have a : |h * d| ≤ η * ω := by
    rw [abs_mul]
    calc |h| * |d| ≤ |h| * (ω * S) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = |h| * S * ω := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh o0
  have n0 : 0 ≤ |h| * S := by positivity
  have n1 : 0 ≤ |g| * S := by positivity
  have b : |r3 g h m| * S ^ 2 ≤ η ^ 2 + γ * η + μ := by
    have t : |r3 g h m| ≤ |h| ^ 2 + |g| * |h| + |m| := by
      unfold r3
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_pow _ _).le (abs_mul _ _).le)) le_rfl)
    calc |r3 g h m| * S ^ 2 ≤ (|h| ^ 2 + |g| * |h| + |m|) * S ^ 2 := mul_le_mul_of_nonneg_right t (by positivity)
      _ = (|h| * S) ^ 2 + (|g| * S) * (|h| * S) + |m| * S ^ 2 := by ring
      _ ≤ _ := add_le_add (add_le_add (pow_le_pow_left₀ n0 hh 2) (mul_le_mul hg hh n0 (n1.trans hg))) hm
  have c : |r3 g h m * d ^ 2 / 2| ≤ (η ^ 2 + γ * η + μ) * ω ^ 2 / 2 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    calc |r3 g h m| * |d| ^ 2 ≤ |r3 g h m| * (ω * S) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd 2) (abs_nonneg _)
      _ = |r3 g h m| * S ^ 2 * ω ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)
  have W : |w| ≤ η * ω + (η ^ 2 + γ * η + μ) * ω ^ 2 / 2 := by rw [hw]; exact (abs_add_le _ _).trans (add_le_add a c)
  have W2 := pow_le_pow_left₀ (abs_nonneg _) W 2
  rw [sq_abs] at W2
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (by rw [abs_one]) W)) ?_)
  rw [abs_of_nonneg (sq_nonneg w)]; exact W2
end

/-- A product compared with a constant. -/
theorem prod_le {X Y C : Binary64} {c : ℝ} (fX : Fin64 X) (fY : Fin64 Y) (hC : Fin64 C ∧ val C = c) (h : |val X * val Y| ≤ 2 ^ 1000) (hc : X * Y ≤ C) :
    val X * val Y ≤ (1 + 1 / 2 ^ 51) * |c| + 1 / 2 ^ 900 := by
  have f := mul_fin fX fY (h.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have l := (ExecFloat.Binary.le_iff_toReal_le f hC.1).1 hc
  change val (X * Y) ≤ val C at l
  rw [hC.2] at l
  have r := (abs_le.1 (rn64 (val X * val Y))).1
  rw [← mul_val f] at r
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 * (1 / 2 ^ 900) := by norm_num
  have a := le_abs_self c
  generalize (1 : ℝ) / 2 ^ 1000 = z at *
  have b : (0 : ℝ) < 1 / 2 ^ 900 := by positivity
  generalize (1 : ℝ) / 2 ^ 900 = z' at *
  rcases le_or_gt (val X * val Y) 0 with k | k
  · have := abs_nonneg c; norm_num; linarith only [k, this, b]
  · rw [abs_of_pos k] at r
    norm_num at r ⊢; linarith only [r, l, t, a, b, abs_nonneg c]

/-! ## The check -/

namespace St
def kDD : ℕ := 0x3ff0080000000000
def e16 : ℕ := 0x3ef0000000000000
def e20 : ℕ := 0x3eb0000000000000
def e12 : ℕ := 0x3f30000000000000
def z4 : ℕ := 0x3fb0000000000000
def z2 : ℕ := 0x3fd0000000000000
def z3 : ℕ := 0x3fc0000000000000
def z8 : ℕ := 0x3f70000000000000
/- The windows: 1/29, 1/29, 1/25, 1/800 and 3/65, 1/8.02, 1/81, 1/1160. -/
def a1 : ℕ := 0x3fa1a7b9611a7b96
def a3 : ℕ := 0x3fa47ae147ae147b
def a4 : ℕ := 0x3f547ae147ae147b
def b1 : ℕ := 0x3fa7a17a17a17a18
def b2 : ℕ := 0x3fbfeb9231cba6a0
def b3 : ℕ := 0x3f8948b0fcd6e9e0
def b4 : ℕ := 0x3f4c3f8f01c3f8f0
end St

abbrev ab (X : Binary64) : Binary64 := ExecFloat.Binary.abs X

/-- Nothing overflows. -/
def Sized (U G H M : Binary64) : Prop :=
  ab U ≤ f64w z4 ∧ ab U * G ≤ f64w z2 ∧ ab U * ab H ≤ f64w z3 ∧ ab U * ab U * M ≤ f64w z8

/-- The interval of the windows. -/
def ddF (DL G : Binary64) : Binary64 := ab DL * f64w kDD + if f64w e16 / G < f64w e20 then f64w e16 / G else f64w e20

section
variable {U G H M Sg : Binary64} {u g h m s : ℝ}

private theorem w2 {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (f64w w) ∧ val (f64w w) = q := of_decodes h

/-- The scale of the start. -/
theorem size (I : StepIn U G H M Sg u g h m s) (hs : Sized U G H M) :
    g * max |val U| (1 / 2 ^ 150) ≤ 13 / 50 ∧ |h| * max |val U| (1 / 2 ^ 150) ≤ 13 / 100 ∧ m * max |val U| (1 / 2 ^ 150) ^ 2 ≤ 1 / 250 ∧
    StIn (max |val U| (1 / 2 ^ 150)) (1 / 16) 1 (13 / 50) (13 / 100) (1 / 250) U G H M Sg g h m s := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have fa := abs_fin I.fU
  have va := val_abs I.fU
  have fh := abs_fin I.fH
  have vh := val_abs I.fH
  have c1 := w2 (w := z4) (q := 1 / 16) (by decide +kernel)
  have c2 := w2 (w := z2) (q := 1 / 4) (by decide +kernel)
  have c3 := w2 (w := z3) (q := 1 / 8) (by decide +kernel)
  have c4 := w2 (w := z8) (q := 1 / 256) (by decide +kernel)
  have g0 : 0 < g := lt_of_lt_of_le (by positivity) I.g0
  have k1 : |val U| ≤ 1 / 16 := by
    have := (ExecFloat.Binary.le_iff_toReal_le fa c1.1).1 h1
    change val (ab U) ≤ val (f64w z4) at this
    rw [va, c1.2] at this; push_cast at this; exact this
  have a0 := abs_nonneg (val U)
  obtain ⟨α, hα⟩ : ∃ α, |val U| = α := ⟨_, rfl⟩
  rw [hα] at va k1 a0 ⊢
  obtain ⟨G1, G2⟩ := abs_le.1 I.G
  have G3 : val G ≤ 2 ^ 131 := by have := I.g1; norm_num at G2 this ⊢; linarith only [G2, this]
  have G0 : 0 < val G := by norm_num at G1; linarith only [G1, g0]
  have H2 := abs_sub_abs_le_abs_sub (val H) h
  have H3 := abs_sub_abs_le_abs_sub h (val H)
  rw [abs_sub_comm h (val H)] at H3
  have IH := I.H
  have Hb : |val H| ≤ 2 ^ 132 := by have := I.g1; have := I.h1; norm_num at IH ‹g ≤ _› ‹|h| ≤ _› ⊢; linarith only [IH, H2, ‹g ≤ _›, ‹|h| ≤ _›]
  obtain ⟨M1, M2⟩ := abs_le.1 I.M
  have M3 : val M ≤ 2 ^ 131 := by have := I.m1; norm_num at M2 this ⊢; linarith only [M2, this, I.m0]
  have M0 : 0 ≤ val M := by have := I.m0; norm_num at M1; linarith only [M1, this]
  have big : (2 : ℝ) ^ 132 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have sm : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have cap : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 2 ^ 132 → |x * y| ≤ 2 ^ 1000 := fun {x y} hx hx' hy hy' => by
    rw [abs_of_nonneg (mul_nonneg hx hy)]; exact (mul_le_of_le_one_left hy hx').trans (hy'.trans big)
  have b132 : (2 : ℝ) ^ 131 ≤ 2 ^ 132 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have p2 := prod_le fa I.fG c2 (by rw [va]; exact cap a0 (by linarith only [k1]) G0.le (G3.trans b132)) h2
  have p3 := prod_le fa fh c3 (by rw [va, vh]; exact cap a0 (by linarith only [k1]) (abs_nonneg _) Hb) h3
  -- the square
  have q1 : α * α ≤ 1 / 256 := by
    have := mul_le_mul k1 k1 a0 (by norm_num); norm_num at this ⊢; exact this
  have q0 := mul_nonneg a0 a0
  have fq := mul_fin fa fa (by
    rw [va, abs_of_nonneg q0]; exact q1.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num : (0 : ℤ) ≤ 1023))))
  have rq := rn64 (val (ab U) * val (ab U))
  rw [← mul_val fq, va, abs_of_nonneg q0] at rq
  obtain ⟨r1, r2⟩ := abs_le.1 rq
  have sq : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have p4 := prod_le fq I.fM c4 (by
    rw [abs_mul, abs_of_nonneg M0]
    have : |val (ab U * ab U)| ≤ 1 := by
      have t2 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 4 := by norm_num
      generalize (1 : ℝ) / 2 ^ 1000 = z at *
      generalize (1 : ℝ) / 2 ^ 200 = z' at *
      norm_num at r1 r2; rw [abs_le]; constructor <;> linarith only [r1, r2, q1, q0, sq, t2]
    exact (mul_le_of_le_one_left M0 this).trans (M3.trans (b132.trans big))) h4
  have p4' : α * α * val M ≤ 1 / 255 := by
    have t := mul_le_mul_of_nonneg_right r1 M0
    have t2 : (1 : ℝ) / 2 ^ 1000 * val M ≤ 1 / 2 ^ 60 := (mul_le_mul sq M3 M0 (by positivity)).trans (by norm_num)
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    generalize (1 : ℝ) / 2 ^ 900 = z' at *
    push_cast at p4
    norm_num at t t2 p4 sm ⊢; linarith only [t, t2, p4, sm]
  rw [va] at p2 p3
  rw [vh] at p3
  push_cast at p2 p3
  generalize (1 : ℝ) / 2 ^ 900 = z' at *
  have ug : α * g ≤ 1 / 4 + 1 / 2 ^ 20 := by
    have t := mul_le_mul_of_nonneg_left G1 a0
    have t2 := mul_nonneg a0 g0.le
    norm_num at t p2 sm ⊢; linarith only [t, p2, sm, t2]
  have uh : α * |h| ≤ 1 / 8 + 1 / 2 ^ 20 := by
    have t := mul_le_mul_of_nonneg_left (H3.trans IH) a0
    have t2 := mul_nonneg a0 (abs_nonneg h)
    norm_num at t p3 sm ug ⊢; linarith only [t, p3, sm, t2, ug]
  have um : α ^ 2 * m ≤ 1 / 254 := by
    have t := mul_le_mul_of_nonneg_left M1 q0
    have t2 := mul_nonneg q0 I.m0
    norm_num at t p4' ⊢; linarith only [t, p4', t2]
  have X : g * max α (1 / 2 ^ 150) ≤ 13 / 50 ∧ |h| * max α (1 / 2 ^ 150) ≤ 13 / 100 ∧ m * max α (1 / 2 ^ 150) ^ 2 ≤ 1 / 250 := by
    refine ⟨?_, ?_, ?_⟩
    · rcases max_cases α (1 / 2 ^ 150 : ℝ) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · norm_num at ug ⊢; linarith only [ug]
      · have := I.g1; norm_num at this ⊢; linarith only [this]
    · rcases max_cases α (1 / 2 ^ 150 : ℝ) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · norm_num at uh ⊢; linarith only [uh]
      · have := I.h1; norm_num at this ⊢; linarith only [this]
    · rcases max_cases α (1 / 2 ^ 150 : ℝ) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · norm_num at um ⊢; linarith only [um]
      · have := I.m1; norm_num at this ⊢; linarith only [this]
  refine ⟨X.1, X.2.1, X.2.2, I.scale ⟨le_max_right _ _, max_le (by push_cast; exact k1) (by norm_num), by norm_num⟩
    (by push_cast; rw [one_mul, hα]; exact le_max_left _ _) (by push_cast; exact X.1) (by push_cast; exact X.2.1) (by push_cast; exact X.2.2)⟩

theorem ScB.box1 {S : ℝ} {B e : ℚ} {X : Binary64} {x : ℝ} (h : ScB S ⟨1, B, e⟩ X x) : Fin64 X ∧ |x| ≤ B * S ∧ |val X - x| ≤ e * S := by
  obtain ⟨a, b, c⟩ := h; exact ⟨a, by simpa using b, by simpa using c⟩

theorem ScB.self1 {S : ℝ} {B : ℚ} {X : Binary64} (f : Fin64 X) (h : |val X| ≤ B * S) : ScB S ⟨1, B, 0⟩ X (val X) := ⟨f, by simpa using h, by simp⟩

/-- The computed numbers, crudely. -/
theorem crude {S : ℝ} (I : StIn S (1 / 16) 1 (13 / 50) (13 / 100) (1 / 250) U G H M Sg g h m s) :
    let d := d1F U G H M
    let F := resF U G H M Sg d
    Fin64 d ∧ Fin64 F ∧ Fin64 (dlF F G H M d) ∧ |val U| ≤ 11 / 10 * |val d| + 1 / 2 ^ 24 * S ∧ |val d| ≤ 109 / 100 * S ∧
      |val (dlF F G H M d)| ≤ 1 ∧ |val (dlF F G H M d) - (val d - val F * (1 - (h * val d + r3 g h m * val d ^ 2 / 2) + (h * val d + r3 g h m * val d ^ 2 / 2) ^ 2))| ≤ 1 / 2 ^ 22 * S := by
  intro d F
  have p := I.sc.pos
  obtain ⟨f1, -, e1⟩ := ScB.box1 (d1_near (B := 1083 / 1000) (e := 25200 / 2 ^ 40) I (by decide +kernel))
  have eU := (ScB.box1 I.U).2.1
  set t := val U * (-(h * (1 / 2)) + (2 * (h * (1 / 2) * (h * (1 / 2))) - r3 g h m * (1 / 6)) * val U) with ht
  have ed : val U + val U * val U * (-(h * (1 / 2)) + (2 * (h * (1 / 2) * (h * (1 / 2))) - r3 g h m * (1 / 6)) * val U) = val U * (1 + t) := by rw [ht]; ring
  rw [ed] at e1
  have t1 : |t| ≤ 83 / 1000 := by
    have := t_near I (B := 83 / 1000) (e := 1) (by decide +kernel)
    push_cast at this; rw [ht]; exact this
  obtain ⟨t2, t3⟩ := abs_le.1 t1
  have m1 : |val U * (1 + t)| = |val U| * (1 + t) := by rw [abs_mul, abs_of_pos (by linarith only [t2] : 0 < 1 + t)]
  have a0 := abs_nonneg (val U)
  have k1 := mul_le_mul_of_nonneg_left t2 a0
  have k2 := mul_le_mul_of_nonneg_left t3 a0
  have s1 := abs_sub_abs_le_abs_sub (val d) (val U * (1 + t))
  have s2 := abs_sub_abs_le_abs_sub (val U * (1 + t)) (val d)
  rw [abs_sub_comm (val U * (1 + t))] at s2
  rw [m1] at s1 s2
  have dS : |val d| ≤ 109 / 100 * S := by push_cast at e1 eU; norm_num at e1 eU ⊢; linarith only [e1, eU, s1, k2, p]
  obtain ⟨f2, b2, e2⟩ := ScB.box1 (res_near (B := 22 / 10) (e := 27000 / 2 ^ 40) (ω := 109 / 100) (d := d) I (ScB.self1 f1 (by push_cast; exact dS)) (by decide +kernel))
  have FS : |val F| ≤ 23 / 10 * S := by
    have := abs_sub_abs_le_abs_sub (val F) (tay h (r3 g h m) (r4 g h m s) (r5 g h m s) (val d) - val U)
    push_cast at e2 b2; norm_num at e2 b2 ⊢; linarith only [this, e2, b2, p]
  obtain ⟨f3, b3, e3⟩ := ScB.box1 (dl_near (B := 4) (e := 1 / 2 ^ 22) (ω := 109 / 100) (ρ := 23 / 10) (d := d) (F := F) I (ScB.self1 f1 (by push_cast; exact dS))
    (ScB.self1 f2 (by push_cast; exact FS)) (by decide +kernel) rfl)
  refine ⟨f1, f2, f3, ?_, dS, ?_, by push_cast at e3; exact e3⟩
  swap
  · have h := I.sc.hi
    have := (abs_sub_abs_le_abs_sub _ _).trans e3
    push_cast at b3 h this; norm_num at h this; linarith only [this, b3, h, p]
  push_cast at e1; norm_num at e1 ⊢; linarith only [e1, s2, k1, p, a0]
end

end Mathri.Special.BetaincInv.F32
