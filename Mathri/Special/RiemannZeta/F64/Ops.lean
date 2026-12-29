/-
The straight-line kernels (`Mathri.IR.SL`) of the binary64 `riemann_zeta`, with FMA and without, and the
polynomials they stand for:

* `eOps`: `λh - 4` as a pair (`eK_close`);
* `nOps`: `R(h)` of degree 21 as a pair: its leading coefficients and the products by `h` keep
  their errors, and few operations round values as large as the next coefficients (`nK_close`);
* `mOps`: `h·(s + l)·(E + El)` as a pair (`mK_close`);
* `pOps`: `P(h)` of degree 14 as a pair (`pK_close`).

The rounding errors are bounded by computation (`SL.absRun`), relative to `ρ = |h|`.
-/
module

public import Mathri.IR.SL.Bound
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact

@[expose] public section

namespace Mathri.Special.RiemannZeta.F64

open Mathri.F64 Mathri.IR FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `(dh, dl)`, the latest `dl`, `dh` the third latest. -/
def eOps (f : Bool) : List SL.Op :=
  if f then sl% [la, h] {
    (d, de) := h * la;
    (dh, dhe) := 0xc010000000000000 + d;
    dl := dhe + de; }
  else sl% [la, h] {
    (d, de) := dk(h, la);
    (dh, dhe) := 0xc010000000000000 + d;
    dl := dhe + de; }

/-- With FMA. -/
def nOpsF : List SL.Op := sl% [r0, r0l, r1, r2, r2l, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    a14, a15, a16, a17, a18, h] {
  u := h * h;
  u4 := u * u;
  u8 := u4 * u4;
  c0 := fma(h, a3, a2);
  c1 := fma(h, a5, a4);
  c2 := fma(h, a7, a6);
  c3 := fma(h, a9, a8);
  c4 := fma(h, a11, a10);
  c5 := fma(h, a13, a12);
  c6 := fma(h, a15, a14);
  c7 := fma(h, a17, a16);
  d0 := fma(u, c1, c0);
  d1 := fma(u, c3, c2);
  d2 := fma(u, c5, c4);
  d3 := fma(u, c7, c6);
  e0 := fma(u4, d1, d0);
  e1 := fma(u4, d3, d2);
  e2 := fma(u8, a18, e1);
  q := fma(u8, e2, e0);
  q4 := fma(h, q, a1);
  k3 := h * a0;
  (y, ye) := u * q4;
  (t0, t1) := r2 + y;
  (t, t2) := t0 + k3;
  t3 := t1 + ye;
  te := t2 + t3;
  (g, ge) := h * t;
  (p, pe) := h * g;
  (s, e) := r0 + p;
  tl := te + r2l;
  m1 := fma(h, r1, r0l);
  m2 := fma(u, tl, m1);
  m3 := fma(h, ge, m2);
  m4 := pe + m3;
  l := e + m4; }

/-- Without FMA. -/
def nOpsN : List SL.Op := sl% [r0, r0l, r1, r2, r2l, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    a14, a15, a16, a17, a18, h] {
  u := h * h;
  u4 := u * u;
  u8 := u4 * u4;
  z1 := h * a3;
  c0 := z1 + a2;
  z2 := h * a5;
  c1 := z2 + a4;
  z3 := h * a7;
  c2 := z3 + a6;
  z4 := h * a9;
  c3 := z4 + a8;
  z5 := h * a11;
  c4 := z5 + a10;
  z6 := h * a13;
  c5 := z6 + a12;
  z7 := h * a15;
  c6 := z7 + a14;
  z8 := h * a17;
  c7 := z8 + a16;
  z9 := u * c1;
  d0 := z9 + c0;
  z10 := u * c3;
  d1 := z10 + c2;
  z11 := u * c5;
  d2 := z11 + c4;
  z12 := u * c7;
  d3 := z12 + c6;
  z13 := u4 * d1;
  e0 := z13 + d0;
  z14 := u4 * d3;
  e1 := z14 + d2;
  z15 := u8 * a18;
  e2 := z15 + e1;
  z16 := u8 * e2;
  q := z16 + e0;
  z17 := h * q;
  q4 := z17 + a1;
  k3 := h * a0;
  (y, ye) := dk(u, q4);
  (t0, t1) := r2 + y;
  (t, t2) := t0 + k3;
  t3 := t1 + ye;
  te := t2 + t3;
  (g, ge) := dk(h, t);
  (p, pe) := dk(h, g);
  (s, e) := r0 + p;
  tl := te + r2l;
  z18 := h * r1;
  m1 := z18 + r0l;
  z19 := u * tl;
  m2 := z19 + m1;
  z20 := h * ge;
  m3 := z20 + m2;
  m4 := pe + m3;
  l := e + m4; }

/-- With FMA. -/
def mOpsF : List SL.Op := sl% [h, s, l, E, El] {
  (a, ae) := h * s;
  (v, ve) := a * E;
  E2 := E + El;
  al := fma(h, l, ae);
  w1 := al * E2;
  w2 := fma(a, El, w1);
  w := ve + w2; }

/-- Without FMA. -/
def mOpsN : List SL.Op := sl% [h, s, l, E, El] {
  (a, ae) := dk(h, s);
  (v, ve) := dk(a, E);
  E2 := E + El;
  z21 := h * l;
  al := z21 + ae;
  w1 := al * E2;
  z22 := a * El;
  w2 := z22 + w1;
  w := ve + w2; }

/-- The places of `s` and of `v` from the latest. -/
def nS (f : Bool) : ℕ := if f then 7 else 10
def mV (f : Bool) : ℕ := if f then 6 else 8

/-- With FMA. -/
def pOpsF : List SL.Op := sl% [p0, p0l, p1, p1l, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, h] {
  u := h * h;
  u4 := u * u;
  u8 := u4 * u4;
  c0 := fma(h, a3, a2);
  c1 := fma(h, a5, a4);
  c2 := fma(h, a7, a6);
  c3 := fma(h, a9, a8);
  c4 := fma(h, a11, a10);
  d0 := fma(u, c1, c0);
  d1 := fma(u, c3, c2);
  d2 := fma(u, a12, c4);
  e0 := fma(u4, d1, d0);
  q := fma(u8, d2, e0);
  q3 := fma(h, q, a1);
  q2 := fma(h, q3, a0);
  (p, pe) := h * p1;
  (s, e) := p0 + p;
  m1 := fma(h, p1l, p0l);
  m2 := fma(u, q2, m1);
  m3 := pe + m2;
  l := e + m3; }

/-- Without FMA. -/
def pOpsN : List SL.Op := sl% [p0, p0l, p1, p1l, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, h] {
  u := h * h;
  u4 := u * u;
  u8 := u4 * u4;
  z1 := h * a3;
  c0 := z1 + a2;
  z2 := h * a5;
  c1 := z2 + a4;
  z3 := h * a7;
  c2 := z3 + a6;
  z4 := h * a9;
  c3 := z4 + a8;
  z5 := h * a11;
  c4 := z5 + a10;
  z6 := u * c1;
  d0 := z6 + c0;
  z7 := u * c3;
  d1 := z7 + c2;
  z8 := u * a12;
  d2 := z8 + c4;
  z9 := u4 * d1;
  e0 := z9 + d0;
  z10 := u8 * d2;
  q := z10 + e0;
  z11 := h * q;
  q3 := z11 + a1;
  z12 := h * q3;
  q2 := z12 + a0;
  (p, pe) := dk(h, p1);
  (s, e) := p0 + p;
  z13 := h * p1l;
  m1 := z13 + p0l;
  z14 := u * q2;
  m2 := z14 + m1;
  m3 := pe + m2;
  l := e + m3; }

/-- The place of `s` from the latest. -/
def pS (f : Bool) : ℕ := if f then 5 else 7

def nOps (f : Bool) : List SL.Op := if f then nOpsF else nOpsN
def mOps (f : Bool) : List SL.Op := if f then mOpsF else mOpsN
def pOps (f : Bool) : List SL.Op := if f then pOpsF else pOpsN

/-- The value of a word. -/
noncomputable def wv (w : Nat) : ℝ := val (SL.word w)

/-- `R(h)` from its 24 words. -/
noncomputable def polR (ws : List Nat) (h : ℝ) : ℝ :=
  let a := fun i => wv (ws.getD i 0)
  a 0 + a 1 + h * (a 2 + h * (a 3 + a 4 + h * (a 5 + h * (a 6 + h * (a 7 + h * (a 8 + h * (a 9 + h * (a 10 +
    h * (a 11 + h * (a 12 + h * (a 13 + h * (a 14 + h * (a 15 + h * (a 16 + h * (a 17 + h * (a 18 + h * (a 19 +
      h * (a 20 + h * (a 21 + h * (a 22 + h * a 23))))))))))))))))))))

/-- `P(h)` from its 17 words. -/
noncomputable def polP (ws : List Nat) (h : ℝ) : ℝ :=
  let a := fun i => wv (ws.getD i 0)
  a 0 + a 1 + h * (a 2 + a 3 + h * (a 4 + h * (a 5 + h * (a 6 + h * (a 7 + h * (a 8 + h * (a 9 + h * (a 10 +
    h * (a 11 + h * (a 12 + h * (a 13 + h * (a 14 + h * (a 15 + h * a 16)))))))))))))

/-- The inputs, the latest first. -/
def nIn (ws : List Nat) (h : Binary64) : List Binary64 := h :: ws.reverse.map SL.word
def pIn (ws : List Nat) (h : Binary64) : List Binary64 := h :: ws.reverse.map SL.word

/-- `(s, l)` of `R`. -/
def nK (f : Bool) (ws : List Nat) (h : Binary64) : Binary64 × Binary64 :=
  ((SL.run (nOps f) (nIn ws h)).getD (nS f) (SL.word 0), (SL.run (nOps f) (nIn ws h)).getD 0 (SL.word 0))

/-- `(v, w)` of the product. -/
def mK (f : Bool) (h s l E El : Binary64) : Binary64 × Binary64 :=
  ((SL.run (mOps f) [El, E, l, s, h]).getD (mV f) (SL.word 0), (SL.run (mOps f) [El, E, l, s, h]).getD 0 (SL.word 0))

/-- `(s, l)` of `P`. -/
def pK (f : Bool) (ws : List Nat) (h : Binary64) : Binary64 × Binary64 :=
  ((SL.run (pOps f) (pIn ws h)).getD (pS f) (SL.word 0), (SL.run (pOps f) (pIn ws h)).getD 0 (SL.word 0))

/-- `(dh, dl)`. -/
def eK (f : Bool) (la h : Binary64) : Binary64 × Binary64 :=
  ((SL.run (eOps f) [h, la]).getD 2 (SL.word 0), (SL.run (eOps f) [h, la]).getD 0 (SL.word 0))

/-- The polynomial of the program on `a1, …, a18`. -/
private noncomputable def nq (a : ℕ → ℝ) (h : ℝ) : ℝ :=
  h * (h * h * (h * h) * (h * h * (h * h)) * (h * h * (h * h) * (h * h * (h * h)) * a 18 +
    (h * h * (h * h) * (h * h * (h * a 17 + a 16) + (h * a 15 + a 14)) +
      (h * h * (h * a 13 + a 12) + (h * a 11 + a 10)))) +
    (h * h * (h * h) * (h * h * (h * a 9 + a 8) + (h * a 7 + a 6)) +
      (h * h * (h * a 5 + a 4) + (h * a 3 + a 2)))) + a 1

/-- What the last value of `nOps` stands for, `y, t0, t, g, p, s` the leading parts. -/
private noncomputable def nw (r0 r0l r1 r2 r2l : ℝ) (A : ℕ → ℝ) (h y t0 t g p s : ℝ) : ℝ :=
  r0 + p - s + (h * g - p + (h * (h * t - g) +
    (h * h * (t0 + h * A 0 - t + (r2 + y - t0 + (h * h * nq A h - y)) + r2l) + (h * r1 + r0l))))

private theorem nw_eq (r0 r0l r1 r2 r2l : ℝ) (A : ℕ → ℝ) (h y t0 t g p s : ℝ) :
    s + nw r0 r0l r1 r2 r2l A h y t0 t g p s =
      r0 + r0l + h * (r1 + h * (r2 + r2l + h * (A 0 + h * nq A h))) := by
  unfold nw; ring

set_option maxRecDepth 4000 in
private theorem n_ideal (f : Bool) {ws : List Nat} (hl : ws.length = 24) (h : Binary64) :
    (SL.irun (nOps f) (nIn ws h) (val h :: ws.reverse.map wv)).getD (nS f) 0 = val (nK f ws h).1 ∧
    val (nK f ws h).1 + (SL.irun (nOps f) (nIn ws h) (val h :: ws.reverse.map wv)).getD 0 0 = polR ws (val h) := by
  match ws, hl with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23], _ =>
    have key : ∃ y t0 t g p : ℝ,
        (SL.irun (nOps f) (nIn [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
          w19, w20, w21, w22, w23] h) (val h :: [w23, w22, w21, w20, w19, w18, w17, w16, w15,
          w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0].map wv)).getD 0 0 =
        nw (wv w0) (wv w1) (wv w2) (wv w3) (wv w4) (fun i => wv ([w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
          w16, w17, w18, w19, w20, w21, w22, w23].getD i 0)) (val h) y t0 t g p
          (val (nK f [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20,
            w21, w22, w23] h).1) := by
      cases f <;> exact ⟨_, _, _, _, _, rfl⟩
    obtain ⟨y, t0, t, g, p, e⟩ := key
    refine ⟨by cases f <;> rfl, ?_⟩
    refine (congrArg _ e).trans ((nw_eq _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_)
    simp only [polR, nq, List.getD_cons_zero, List.getD_cons_succ]
    ring

private theorem m_ideal (f : Bool) (h s l E El : Binary64) :
    (SL.irun (mOps f) [El, E, l, s, h] [val El, val E, val l, val s, val h]).getD (mV f) 0 =
      val (mK f h s l E El).1 ∧
    val (mK f h s l E El).1 + (SL.irun (mOps f) [El, E, l, s, h] [val El, val E, val l, val s, val h]).getD 0 0 =
      val h * (val s + val l) * (val E + val El) := by
  have key : ∃ a : ℝ, (SL.irun (mOps f) [El, E, l, s, h] [val El, val E, val l, val s, val h]).getD 0 0 =
      a * val E - val (mK f h s l E El).1 +
        (a * val El + (val h * val l + (val h * val s - a)) * (val E + val El)) := by
    cases f <;> exact ⟨_, rfl⟩
  obtain ⟨a, e⟩ := key
  refine ⟨by cases f <;> rfl, (congrArg _ e).trans ?_⟩
  ring

private noncomputable def pq (a : ℕ → ℝ) (h : ℝ) : ℝ :=
  h * (h * (h * h * (h * h) * (h * h * (h * h)) * (h * h * a 12 + (h * a 11 + a 10)) +
    (h * h * (h * h) * (h * h * (h * a 9 + a 8) + (h * a 7 + a 6)) +
      (h * h * (h * a 5 + a 4) + (h * a 3 + a 2)))) + a 1) + a 0

private noncomputable def pw (p0 p0l p1 p1l : ℝ) (A : ℕ → ℝ) (h p s : ℝ) : ℝ :=
  p0 + p - s + (h * p1 - p + (h * h * pq A h + (h * p1l + p0l)))

set_option maxRecDepth 4000 in
private theorem p_ideal (f : Bool) {ws : List Nat} (hl : ws.length = 17) (h : Binary64) :
    (SL.irun (pOps f) (pIn ws h) (val h :: ws.reverse.map wv)).getD (pS f) 0 = val (pK f ws h).1 ∧
    val (pK f ws h).1 + (SL.irun (pOps f) (pIn ws h) (val h :: ws.reverse.map wv)).getD 0 0 = polP ws (val h) := by
  match ws, hl with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16], _ =>
    have key : ∃ p : ℝ,
        (SL.irun (pOps f) (pIn [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16] h)
          (val h :: [w16, w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0].map wv)).getD 0 0 =
        pw (wv w0) (wv w1) (wv w2) (wv w3) (fun i => wv ([w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
          w16].getD i 0)) (val h) p
          (val (pK f [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16] h).1) := by
      cases f <;> exact ⟨_, rfl⟩
    obtain ⟨p, e⟩ := key
    refine ⟨by cases f <;> rfl, (congrArg _ e).trans ?_⟩
    simp only [polP, pw, pq, List.getD_cons_zero, List.getD_cons_succ]
    ring

private theorem four_val : val (SL.word 0xc010000000000000) = -4 := by
  have := (of_decodes (w := 0xc010000000000000) (q := -4) (by decide +kernel)).2
  exact_mod_cast this

private theorem e_ideal (f : Bool) (la h : Binary64) :
    (SL.irun (eOps f) [h, la] [val h, val la]).getD 2 0 = val (eK f la h).1 ∧
    val (eK f la h).1 + (SL.irun (eOps f) [h, la] [val h, val la]).getD 0 0 = val la * val h - 4 := by
  have key : ∃ d : ℝ, (SL.irun (eOps f) [h, la] [val h, val la]).getD 0 0 =
      val (SL.word 0xc010000000000000) + d - val (eK f la h).1 + (val h * val la - d) := by
    cases f <;> exact ⟨_, rfl⟩
  obtain ⟨d, e⟩ := key
  refine ⟨by cases f <;> rfl, (congrArg _ e).trans ?_⟩
  rw [four_val]; ring

/-! ## The bounds -/

theorem goods_get {ρ : ℝ} : ∀ {as : List SL.AV} {xs : List Binary64} {Xs : List ℝ},
    SL.Goods ρ as xs Xs → ∀ {i : Nat} {a : SL.AV}, as[i]? = some a →
      a.Good ρ (xs.getD i (SL.word 0)) (Xs.getD i 0)
  | _ :: _, _ :: _, _ :: _, h, 0, _, hi => by
    obtain rfl := Option.some.inj hi; exact h.1
  | _ :: _, _ :: _, _ :: _, h, i + 1, _, hi => goods_get (i := i) h.2 hi

theorem goods_cst {ρ : ℝ} : ∀ {ws : List Nat} {as : List SL.AV}, ws.mapM SL.cst = some as →
    SL.Goods ρ as (ws.map SL.word) (ws.map wv)
  | [], as, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; trivial
  | w :: ws, as, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    exact ⟨SL.cst_good w ha, goods_cst has⟩

/-- `ρ = |h| ≤ 1`, 0 or at least `2^-60`. -/
def cfg : SL.Cfg := ⟨2 ^ 256, 60⟩

theorem cfg_ok {h : ℝ} (h1 : |h| ≤ 1) (h0 : h = 0 ∨ 1 / 2 ^ 60 ≤ |h|) : cfg.Ok |h| := by
  refine ⟨abs_nonneg _, h1, ?_, ?_⟩
  · rw [SL.S_eq]; unfold cfg; dsimp only; rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_of_le_one_left (pow_nonneg two_pos.le _) h1
  · rcases h0 with h0 | h0
    · left; rw [h0, abs_zero]
    · right
      have := mul_le_mul_of_nonneg_right h0 (by positivity : (0 : ℝ) ≤ 2 ^ 60)
      unfold cfg; norm_num at this ⊢; linarith only [this]

/-- `h`. -/
def hAV : SL.AV := ⟨2 ^ 256, 2 ^ 256, 0, 1, 1074⟩

theorem hAV_good {h : Binary64} (fh : Fin64 h) : hAV.Good |val h| h (val h) := by
  refine ⟨fh, ?_, ?_, ?_, fun k => absurd k (lt_irrefl _)⟩ <;> unfold hAV <;> rw [SL.S_eq] <;> dsimp only
  · rw [pow_one, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
  · rw [pow_one, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
  · rw [sub_self, abs_zero, zero_mul, Nat.cast_zero, zero_mul]

/-- A value between `l/2^256` and `m/2^256` in magnitude. -/
theorem free_good {ρ : ℝ} {x : Binary64} (fx : Fin64 x) {m l : ℕ} (hm : |val x| * 2 ^ 256 ≤ m)
    (hl : l ≤ |val x| * 2 ^ 256) : (⟨m, l, 0, 0, 1074⟩ : SL.AV).Good ρ x (val x) := by
  refine ⟨fx, ?_, ?_, ?_, fun k => absurd k (lt_irrefl _)⟩ <;> dsimp only <;> rw [SL.S_eq, pow_zero, mul_one]
  · exact hm
  · exact hl
  · rw [sub_self, abs_zero, zero_mul, Nat.cast_zero]

/-- What `absRun` says of the latest value and the `i`-th latest, whose ideal is itself. -/
theorem run_spec {ops : List SL.Op} {as : List SL.AV} {i p : ℕ} {l a : SL.AV} {rs : List SL.AV}
    (hrs : SL.absRun cfg ops as = some (l :: rs)) (hai : (l :: rs)[i]? = some a) (hp : l.p = p) (hp' : a.p = p)
    {ρ : ℝ} (ok : cfg.Ok ρ) {xs : List Binary64} {Xs : List ℝ} (hG : SL.Goods ρ as xs Xs)
    (hi : (SL.irun ops xs Xs).getD i 0 = val ((SL.run ops xs).getD i (SL.word 0))) {T : ℝ}
    (hT : val ((SL.run ops xs).getD i (SL.word 0)) + (SL.irun ops xs Xs).getD 0 0 = T) :
    let v := (SL.run ops xs).getD i (SL.word 0)
    let w := (SL.run ops xs).getD 0 (SL.word 0)
    Fin64 v ∧ Fin64 w ∧ |val v + val w - T| * 2 ^ 256 ≤ l.e * ρ ^ p ∧ |val w| * 2 ^ 256 ≤ (l.m + l.e) * ρ ^ p ∧
      a.l * ρ ^ p ≤ |val v| * 2 ^ 256 ∧ |val v| * 2 ^ 256 ≤ a.m * ρ ^ p := by
  intro v w
  have G := SL.absRun_good ok ops hG hrs
  have g0 := goods_get G (i := 0) rfl
  have gi := goods_get G hai
  rw [hi] at gi
  have e0 := g0.2.e
  have m0 := g0.2.val_le
  have l1 := gi.2.l
  have m1 := gi.2.m
  rw [SL.S_eq, hp] at e0 m0
  rw [SL.S_eq, hp'] at l1 m1
  refine ⟨gi.1, g0.1, ?_, ?_, l1, m1⟩
  · rw [← hT, add_sub_add_left_eq_sub]; exact e0
  · exact_mod_cast m0

/-- The check of a pair: its error is at most `κ/2^60` of it. -/
def relOK (l a : SL.AV) (p κ : ℕ) : Bool :=
  decide (l.p = p ∧ a.p = p ∧ 2 ^ 60 * l.e + κ * (l.m + 2 * l.e) ≤ κ * a.l ∧ 2 ^ 201 ≤ a.l ∧ a.m ≤ 2 ^ 316 ∧
    l.m + l.e ≤ 2 ^ 316 ∧ 4 * (l.m + l.e) ≤ a.l)

private theorem rel_spec {ops : List SL.Op} {as : List SL.AV} {i p κ : ℕ} {l a : SL.AV} {rs : List SL.AV}
    (hrs : SL.absRun cfg ops as = some (l :: rs)) (hai : (l :: rs)[i]? = some a) (h : relOK l a p κ = true)
    {ρ : ℝ} (ok : cfg.Ok ρ) {xs : List Binary64} {Xs : List ℝ} (hG : SL.Goods ρ as xs Xs)
    (hi : (SL.irun ops xs Xs).getD i 0 = val ((SL.run ops xs).getD i (SL.word 0))) {T : ℝ}
    (hT : val ((SL.run ops xs).getD i (SL.word 0)) + (SL.irun ops xs Xs).getD 0 0 = T) :
    let v := (SL.run ops xs).getD i (SL.word 0)
    let w := (SL.run ops xs).getD 0 (SL.word 0)
    Fin64 v ∧ Fin64 w ∧ 2 ^ 60 * |val v + val w - T| ≤ κ * |T| ∧ |val w| ≤ 2 ^ 60 * ρ ^ p ∧ |val v| ≤ 2 ^ 60 * ρ ^ p ∧
      1 / 2 ^ 57 * ρ ^ p ≤ |T| := by
  intro v w
  obtain ⟨hp, hp', h1, h2, h3, h4, h5⟩ := of_decide_eq_true h
  obtain ⟨f1, f2, b1, b2, b3, b4⟩ := run_spec hrs hai hp hp' ok hG hi hT
  have r0 := pow_nonneg ok.nonneg p
  generalize ρ ^ p = r at *
  have p0 : (0 : ℝ) < 2 ^ 256 := by positivity
  have c1 := mul_le_mul_of_nonneg_right (by exact_mod_cast h1 : (2 : ℝ) ^ 60 * l.e + κ * (l.m + 2 * l.e) ≤ κ * a.l) r0
  have c2 := mul_le_mul_of_nonneg_right (by exact_mod_cast h2 : (2 : ℝ) ^ 201 ≤ a.l) r0
  have c3 := mul_le_mul_of_nonneg_right (by exact_mod_cast h3 : (a.m : ℝ) ≤ 2 ^ 316) r0
  have c4 := mul_le_mul_of_nonneg_right (by exact_mod_cast h4 : (l.m + l.e : ℝ) ≤ 2 ^ 316) r0
  have c5 := mul_le_mul_of_nonneg_right (by exact_mod_cast h5 : (4 * (l.m + l.e) : ℝ) ≤ a.l) r0
  have e60 : (2 : ℝ) ^ 316 = 2 ^ 60 * 2 ^ 256 := by rw [← pow_add]
  have t0 : |val v| ≤ |T| + |val v + val w - T| + |val w| := by
    have k1 := abs_add_le (val v + val w - T) (T - val w)
    rw [show val v + val w - T + (T - val w) = val v by ring] at k1
    have := abs_sub T (val w)
    linarith only [k1, this]
  have t1 := mul_le_mul_of_nonneg_right t0 p0.le
  rw [add_mul, add_mul] at t1
  have t2 : (2 ^ 60 * |val v + val w - T|) * 2 ^ 256 ≤ (κ * |T|) * 2 ^ 256 := by
    have t3 := mul_le_mul_of_nonneg_left (show (a.l : ℝ) * r - (l.m + 2 * l.e) * r ≤ |T| * 2 ^ 256 by
      linarith only [b1, b2, b3, t1]) (Nat.cast_nonneg (α := ℝ) κ)
    linarith only [c1, b1, t3]
  have t3 := le_of_mul_le_mul_right t2 p0
  refine ⟨f1, f2, t3, ?_, ?_, ?_⟩
  · rw [e60] at c4; exact le_of_mul_le_mul_right (by linarith only [b2, c4]) p0
  · rw [e60] at c3; exact le_of_mul_le_mul_right (by linarith only [b4, c3]) p0
  · have t4 : (1 / 2 ^ 57 * r) * 2 ^ 256 ≤ |T| * 2 ^ 256 := by
      have le0 := mul_nonneg (abs_nonneg (val v + val w - T)) p0.le
      have le1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) l.m) r0
      linarith only [c2, c5, b1, b2, b3, t1, le0, le1]
    exact le_of_mul_le_mul_right t4 p0

/-- `E` in `[2^-12, 1]` and `El` below `2^-40`. -/
def eAV : SL.AV := ⟨2 ^ 256, 2 ^ 244, 0, 0, 1074⟩
def elAV : SL.AV := ⟨2 ^ 216, 0, 0, 0, 1074⟩

/-- The check of the product, from the bounds `l` and `a` of `R`. -/
def mOK (ops : List SL.Op) (i : ℕ) (l a : SL.AV) : Bool :=
  match SL.absRun cfg ops [elAV, eAV, ⟨l.m + l.e, 0, 0, 0, 1074⟩, ⟨a.m, a.l, 0, 0, 1074⟩, hAV] with
  | some (l' :: rs) =>
    match (l' :: rs)[i]? with
    | some a' => relOK l' a' 1 1
    | none => false
  | _ => false

/-- The check of `R` and of the product. -/
def nOK1 (f : Bool) (κ : ℕ) (as : List SL.AV) : Bool :=
  match SL.absRun cfg (nOps f) (hAV :: as) with
  | some (l :: rs) =>
    match (l :: rs)[nS f]? with
    | some a => relOK l a 0 κ && mOK (mOps f) (mV f) l a
    | none => false
  | _ => false

/-- The check of the words of a row `c < 0`: `R` within `κ/2^60`. -/
def nOK (ws : List ℕ) (κ : ℕ) : Bool :=
  match ws.reverse.mapM SL.cst with
  | none => false
  | some as => decide (ws.length = 24) && nOK1 true κ as && nOK1 false κ as

/-- **The kernel of a row `c < 0`.** -/
theorem nK_close {ws : List ℕ} {κ : ℕ} (hk : nOK ws κ = true) (f : Bool) {h E El : Binary64}
    (fh : Fin64 h) (h1 : |val h| ≤ 1) (h0 : val h = 0 ∨ 1 / 2 ^ 60 ≤ |val h|) (fE : Fin64 E) (fEl : Fin64 El)
    (hE0 : 1 / 2 ^ 12 ≤ val E) (hE1 : val E ≤ 1) (hEl : |val El| ≤ 1 / 2 ^ 40) :
    let s := (nK f ws h).1
    let l := (nK f ws h).2
    let v := (mK f h s l E El).1
    let w := (mK f h s l E El).2
    2 ^ 60 * |val s + val l - polR ws (val h)| ≤ κ * |polR ws (val h)| ∧ Fin64 v ∧ Fin64 w ∧
      2 ^ 60 * |val v + val w - val h * (val s + val l) * (val E + val El)| ≤
        |val h * (val s + val l) * (val E + val El)| ∧
      |val w| ≤ 2 ^ 60 * |val h| ∧ |val v| ≤ 2 ^ 60 * |val h| ∧
      1 / 2 ^ 57 * |val h| ≤ |val h * (val s + val l) * (val E + val El)| := by
  intro s l v w
  unfold nOK at hk
  split at hk
  · exact absurd hk Bool.false_ne_true
  rename_i as has
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨hl, k1⟩, k2⟩ := hk
  have k : nOK1 f κ as = true := by cases f; exacts [k2, k1]
  unfold nOK1 at k
  split at k
  swap
  · exact absurd k Bool.false_ne_true
  rename_i lA rs hrs
  split at k
  swap
  · exact absurd k Bool.false_ne_true
  rename_i aA hai
  rw [Bool.and_eq_true] at k
  obtain ⟨kr, km⟩ := k
  have ok := cfg_ok h1 h0
  have G : SL.Goods |val h| (hAV :: as) (nIn ws h) (val h :: ws.reverse.map wv) := ⟨hAV_good fh, goods_cst has⟩
  obtain ⟨i1, i2⟩ := n_ideal f hl h
  obtain ⟨fs, fl, c1, -⟩ := rel_spec hrs hai kr ok G i1 i2
  obtain ⟨hp, hp', -⟩ := of_decide_eq_true kr
  obtain ⟨-, -, -, b2, b3, b4⟩ := run_spec hrs hai hp hp' ok G i1 i2
  rw [pow_zero, mul_one] at b2 b3 b4
  unfold mOK at km
  split at km
  swap
  · exact absurd km Bool.false_ne_true
  rename_i lB rs' hrs'
  split at km
  swap
  · exact absurd km Bool.false_ne_true
  rename_i aB hai'
  have E0 : 0 ≤ val E := le_trans (by positivity) hE0
  have q0 : (0 : ℝ) ≤ 2 ^ 256 := by positivity
  have gE : eAV.Good |val h| E (val E) := by
    refine free_good fE ?_ ?_ <;> rw [abs_of_nonneg E0]
    · rw [Nat.cast_pow, Nat.cast_ofNat]; exact mul_le_of_le_one_left q0 hE1
    · push_cast; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right hE0 q0)
  have gEl : elAV.Good |val h| El (val El) := by
    refine free_good fEl ?_ ?_ <;> push_cast
    · exact (mul_le_mul_of_nonneg_right hEl q0).trans (by norm_num)
    · positivity
  have gl : (⟨lA.m + lA.e, 0, 0, 0, 1074⟩ : SL.AV).Good |val h| l (val l) :=
    free_good fl (by push_cast; exact b2) (by rw [Nat.cast_zero]; positivity)
  have gs : (⟨aA.m, aA.l, 0, 0, 1074⟩ : SL.AV).Good |val h| s (val s) := free_good fs b4 b3
  obtain ⟨j1, j2⟩ := m_ideal f h s l E El
  have G2 : SL.Goods |val h| [elAV, eAV, ⟨lA.m + lA.e, 0, 0, 0, 1074⟩, ⟨aA.m, aA.l, 0, 0, 1074⟩, hAV]
      [El, E, l, s, h] [val El, val E, val l, val s, val h] := ⟨gEl, gE, gl, gs, hAV_good fh, trivial⟩
  have r := rel_spec hrs' hai' km ok G2 j1 j2
  rw [pow_one, Nat.cast_one, one_mul] at r
  exact ⟨c1, r⟩

/-- The check of a pair whose bounds are absolute. -/
def absOK (ops : List SL.Op) (as : List SL.AV) (i Er Lm Mv : ℕ) : Bool :=
  match SL.absRun cfg ops as with
  | some (l :: rs) =>
    match (l :: rs)[i]? with
    | some a => decide (l.p = 0 ∧ a.p = 0 ∧ l.e ≤ 2 ^ Er ∧ l.m + l.e ≤ 2 ^ Lm ∧ a.m ≤ 2 ^ Mv)
    | none => false
  | _ => false

private theorem abs_spec {ops : List SL.Op} {as : List SL.AV} {i Er Lm Mv : ℕ} (h : absOK ops as i Er Lm Mv = true)
    {ρ : ℝ} (ok : cfg.Ok ρ) {xs : List Binary64} {Xs : List ℝ} (hG : SL.Goods ρ as xs Xs)
    (hi : (SL.irun ops xs Xs).getD i 0 = val ((SL.run ops xs).getD i (SL.word 0))) {T : ℝ}
    (hT : val ((SL.run ops xs).getD i (SL.word 0)) + (SL.irun ops xs Xs).getD 0 0 = T) :
    let v := (SL.run ops xs).getD i (SL.word 0)
    let w := (SL.run ops xs).getD 0 (SL.word 0)
    Fin64 v ∧ Fin64 w ∧ |val v + val w - T| ≤ 2 ^ Er / 2 ^ 256 ∧ |val w| ≤ 2 ^ Lm / 2 ^ 256 ∧
      |val v| ≤ 2 ^ Mv / 2 ^ 256 := by
  intro v w
  unfold absOK at h
  split at h
  swap
  · exact absurd h Bool.false_ne_true
  rename_i l rs hrs
  split at h
  swap
  · exact absurd h Bool.false_ne_true
  rename_i a hai
  obtain ⟨hp, hp', h1, h2, h3⟩ := of_decide_eq_true h
  obtain ⟨f1, f2, b1, b2, -, b4⟩ := run_spec hrs hai hp hp' ok hG hi hT
  rw [pow_zero, mul_one] at b1 b2 b4
  have p0 : (0 : ℝ) < 2 ^ 256 := by positivity
  refine ⟨f1, f2, ?_, ?_, ?_⟩ <;> rw [le_div_iff₀ p0]
  · exact b1.trans (by exact_mod_cast h1)
  · exact b2.trans (by exact_mod_cast h2)
  · exact b4.trans (by exact_mod_cast h3)

/-- The check of the words of a row `c ≥ 0`. -/
def pOK (ws : List ℕ) : Bool :=
  match ws.reverse.mapM SL.cst with
  | none => false
  | some as => decide (ws.length = 17) && absOK pOpsF (hAV :: as) 5 198 249 256 && absOK pOpsN (hAV :: as) 7 198 249 256

/-- **The kernel of a row `c ≥ 0`.** -/
theorem pK_close {ws : List ℕ} (hk : pOK ws = true) (f : Bool) {h : Binary64}
    (fh : Fin64 h) (h1 : |val h| ≤ 1) (h0 : val h = 0 ∨ 1 / 2 ^ 60 ≤ |val h|) :
    Fin64 (pK f ws h).1 ∧ Fin64 (pK f ws h).2 ∧
      |val (pK f ws h).1 + val (pK f ws h).2 - polP ws (val h)| ≤ 1 / 2 ^ 58 ∧ |val (pK f ws h).2| ≤ 1 / 2 ^ 7 ∧
      |val (pK f ws h).1| ≤ 1 := by
  unfold pOK at hk
  split at hk
  · exact absurd hk Bool.false_ne_true
  rename_i as has
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨hl, k1⟩, k2⟩ := hk
  have G : SL.Goods |val h| (hAV :: as) (pIn ws h) (val h :: ws.reverse.map wv) := ⟨hAV_good fh, goods_cst has⟩
  have ok := cfg_ok h1 h0
  obtain ⟨i1, i2⟩ := p_ideal f hl h
  have key : ∀ {a b c : ℝ}, a ≤ 2 ^ 198 / 2 ^ 256 ∧ b ≤ 2 ^ 249 / 2 ^ 256 ∧ c ≤ 2 ^ 256 / 2 ^ 256 →
      a ≤ 1 / 2 ^ 58 ∧ b ≤ 1 / 2 ^ 7 ∧ c ≤ 1 := by
    rintro a b c ⟨x, y, z⟩
    exact ⟨x.trans (by norm_num), y.trans (by norm_num), z.trans (by norm_num)⟩
  cases f
  · have k := abs_spec k2 ok G i1 i2
    exact ⟨k.1, k.2.1, key k.2.2⟩
  · have k := abs_spec k1 ok G i1 i2
    exact ⟨k.1, k.2.1, key k.2.2⟩

/-- `λ`: `2^-10 ≤ |λ| ≤ 63/16`. -/
def laAV : SL.AV := ⟨63 * 2 ^ 252, 2 ^ 246, 0, 0, 1074⟩

private theorem e_run : absOK (eOps true) [hAV, laAV] 2 160 210 259 = true ∧
    absOK (eOps false) [hAV, laAV] 2 160 210 259 = true := by decide +kernel

/-- **`λh - 4` as a pair**, for `2^-10 ≤ |λ| ≤ 63/16`. -/
theorem eK_close (f : Bool) {la h : Binary64} (fl : Fin64 la) (hl0 : 1 / 2 ^ 10 ≤ |val la|) (hl : |val la| ≤ 63 / 16) (fh : Fin64 h)
    (h1 : |val h| ≤ 1) (h0 : val h = 0 ∨ 1 / 2 ^ 60 ≤ |val h|) :
    Fin64 (eK f la h).1 ∧ Fin64 (eK f la h).2 ∧
      |val (eK f la h).1 + val (eK f la h).2 - (val la * val h - 4)| ≤ 1 / 2 ^ 96 ∧
      |val (eK f la h).2| ≤ 1 / 2 ^ 46 := by
  have G : SL.Goods |val h| [hAV, laAV] [h, la] [val h, val la] := by
    refine ⟨hAV_good fh, free_good fl ?_ ?_, trivial⟩
    · have := mul_le_mul_of_nonneg_right hl (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      push_cast; refine this.trans (by norm_num)
    · have := mul_le_mul_of_nonneg_right hl0 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      push_cast; exact le_trans (by norm_num) this
  have ok := cfg_ok h1 h0
  obtain ⟨i1, i2⟩ := e_ideal f la h
  have k : absOK (eOps f) [hAV, laAV] 2 160 210 259 = true := by cases f; exacts [e_run.2, e_run.1]
  obtain ⟨a, b, c, d, -⟩ := abs_spec k ok G i1 i2
  refine ⟨a, b, c.trans (by norm_num), d.trans (by norm_num)⟩

end Mathri.Special.RiemannZeta.F64
