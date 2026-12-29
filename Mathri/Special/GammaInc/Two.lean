/-
TwoSum in the analysis of straight-line kernels (`Mathri.IR.SL`). In the program a TwoSum is six operations (`tw`), which `absRun` would
take one by one, losing that the last is the exact error of the first. Here a kernel is a list of steps, an operation or a whole TwoSum:
`flat` gives the program, `irunT` its ideals (the sum is its own ideal, the last value what it lacks), and `absRunT_good` the bounds.
-/
module

public import Mathri.Pow.F64.CR.DdSL
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.IR.SL

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.F64

set_option exponentiation.threshold 2000

inductive Stp where
  | one (o : Op)
  | two (a b : Arg)
  deriving Repr, DecidableEq

/-- `s = a + b`, `t = s - a`, `p = s - t`, `u = a - p`, `w = b - t`, `u + w`. -/
def tw (a b : Arg) : List Op :=
  [.add a b, .sub (.v 0) a.up, .sub (.v 1) (.v 0), .sub a.up.up.up (.v 0), .sub b.up.up.up.up (.v 2), .add (.v 1) (.v 0)]

def flat : List Stp → List Op
  | [] => []
  | .one o :: os => o :: flat os
  | .two a b :: os => tw a b ++ flat os

theorem get_up (a : Arg) (x : Binary64) (xs : List Binary64) : a.up.get (x :: xs) = a.get xs := by
  cases a <;> simp [Arg.up, Arg.get]

/-- The values of a TwoSum, the latest first. -/
def twV (A B : Binary64) : List Binary64 :=
  let s := A + B
  let t := s - A
  let p := s - t
  [(A - p) + (B - t), B - t, A - p, p, t, s]

theorem run_tw (a b : Arg) (os : List Op) (xs : List Binary64) : run (tw a b ++ os) xs = run os (twV (a.get xs) (b.get xs) ++ xs) := by
  simp only [tw, List.cons_append, List.nil_append, run, Op.eval, get_up, twV]
  simp only [Arg.get, List.getD_cons_zero, List.getD_cons_succ]

/-- The ideals. -/
noncomputable def irunT : List Stp → List Binary64 → List ℝ → List ℝ
  | [], _, Xs => Xs
  | .one o :: os, xs, Xs => irunT os (o.eval xs ++ xs) (o.ideal xs Xs ++ Xs)
  | .two a b :: os, xs, Xs =>
    let V := twV (a.get xs) (b.get xs)
    irunT os (V ++ xs) ((a.ideal Xs + b.ideal Xs - val (a.get xs + b.get xs)) :: (V.tail.map val ++ Xs))

/-- Bounds that say no more than that the value is finite. -/
def junk : AV := ⟨2 ^ 1256, 0, 0, 0, 1074⟩

def Stp.av (c : Cfg) (as : List AV) : Stp → Option (List AV)
  | .one o => o.av c as
  | .two x y => do
    let a ← x.av as
    let b ← y.av as
    let s := a.addX c b
    let r ← s.rnd c
    if (a.lower c 0).m + (a.lower c 0).e ≤ 2 ^ 1156 ∧ (b.lower c 0).m + (b.lower c 0).e ≤ 2 ^ 1156 then
      some (⟨r.e, 0, s.e, s.p, r.g⟩ :: [junk, junk, junk, junk, ⟨s.m + r.e, s.l - r.e, 0, s.p, r.g⟩]) else none

def absRunT (c : Cfg) : List Stp → List AV → Option (List AV)
  | [], as => some as
  | o :: os, as => do absRunT c os ((← o.av c as) ++ as)

/-! ## The ideals as reals -/

/-- `irunT` with given reals for the first values: one for an operation, five for a TwoSum. -/
noncomputable def irunTG : List Stp → List ℝ → List ℝ → List ℝ
  | [], _, Xs => Xs
  | .one o :: os, ps, Xs => irunTG os ps.tail (o.idealG (ps.headD 0) Xs ++ Xs)
  | .two a b :: os, ps, Xs => irunTG os (ps.drop 5)
      ((a.ideal Xs + b.ideal Xs - ps.getD 4 0) :: ps.getD 0 0 :: ps.getD 1 0 :: ps.getD 2 0 :: ps.getD 3 0 :: ps.getD 4 0 :: Xs)

theorem irunT_eq : ∀ (os : List Stp) (xs : List Binary64) (Xs : List ℝ), ∃ ps, irunT os xs Xs = irunTG os ps Xs
  | [], _, _ => ⟨[], rfl⟩
  | .one o :: os, xs, Xs => by
    have h : ∃ p, o.ideal xs Xs = o.idealG p Xs := by
      cases o with
      | sum2 a b => exact ⟨val (a.get xs + b.get xs), rfl⟩
      | prod2 a b => exact ⟨val (a.get xs * b.get xs), rfl⟩
      | dek2 a b => exact ⟨val (a.get xs * b.get xs), rfl⟩
      | _ => exact ⟨0, rfl⟩
    obtain ⟨p, hp⟩ := h
    obtain ⟨ps, hps⟩ := irunT_eq os (o.eval xs ++ xs) (o.idealG p Xs ++ Xs)
    exact ⟨p :: ps, by simp only [irunT, irunTG, hp, hps, List.tail_cons, List.headD_cons]⟩
  | .two a b :: os, xs, Xs => by
    let V := twV (a.get xs) (b.get xs)
    obtain ⟨ps, hps⟩ := irunT_eq os (V ++ xs) ((a.ideal Xs + b.ideal Xs - val (a.get xs + b.get xs)) :: (V.tail.map val ++ Xs))
    refine ⟨V.tail.map val ++ ps, ?_⟩
    simp only [irunT, irunTG]
    rw [hps]
    simp [V, twV]

/-! ## Soundness -/

variable {c : Cfg} {ρ : ℝ}

/-- `t2s_spec` with the values in between finite, and at most `2^1000`. -/
theorem tw_fin {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 900) (hb : |val b| ≤ 2 ^ 900) :
    ∀ x ∈ (twV a b).tail, Fin64 x ∧ |val x| ≤ 2 ^ 1000 := by
  have h9 : (2 : ℝ) ^ 900 * 128 ≤ 2 ^ 1000 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by norm_num)
  have h900 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 900 = T at *
  have rn : ∀ (x M : ℝ), |x| ≤ T * M → 1 ≤ M → |Model.roundAt fmt x| ≤ T * (2 * M) := fun x M h hM => by
    have h1 := abs_le_of_sub (rerr x)
    have h2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 1 by norm_num) (abs_nonneg x)
    have h4 := mul_le_mul_of_nonneg_left hM (zero_le_one.trans h900)
    have h5 : |Model.roundAt fmt x| ≤ T * M + 1 / 2 * (T * M) + 1 / 2 ^ 1000 := by linarith only [h1, h2, h]
    linarith only [h5, h4, tiny, h900, h, mul_le_mul_of_nonneg_left hM (sub_nonneg.2 h900)]
  have fit : ∀ {x M : ℝ}, |x| ≤ T * M → M ≤ 128 → |x| ≤ 2 ^ 1000 := fun h hM =>
    h.trans ((mul_le_mul_of_nonneg_left hM (zero_le_one.trans h900)).trans h9)
  have hs0 : |val a + val b| ≤ T * 2 := by have := abs_add_le (val a) (val b); linarith only [this, ha, hb]
  obtain ⟨fs, vs, -⟩ := op_add fa fb (fit hs0 (by norm_num))
  have hs : |val (a + b)| ≤ T * 4 := by rw [vs]; exact (rn _ 2 hs0 (by norm_num)).trans (le_of_eq (by ring))
  have ht0 : |val (a + b) - val a| ≤ T * 5 := by have := abs_sub (val (a + b)) (val a); linarith only [this, hs, ha]
  obtain ⟨ft, vt, -⟩ := op_sub fs fa (fit ht0 (by norm_num))
  have ht : |val (a + b - a)| ≤ T * 10 := by rw [vt]; exact (rn _ 5 ht0 (by norm_num)).trans (le_of_eq (by ring))
  have hp0 : |val (a + b) - val (a + b - a)| ≤ T * 14 := by have := abs_sub (val (a + b)) (val (a + b - a)); linarith only [this, hs, ht]
  obtain ⟨fp, vp, -⟩ := op_sub fs ft (fit hp0 (by norm_num))
  have hp : |val (a + b - (a + b - a))| ≤ T * 28 := by rw [vp]; exact (rn _ 14 hp0 (by norm_num)).trans (le_of_eq (by ring))
  have hu0 : |val a - val (a + b - (a + b - a))| ≤ T * 29 := by
    have := abs_sub (val a) (val (a + b - (a + b - a))); linarith only [this, ha, hp]
  obtain ⟨fu, vu, -⟩ := op_sub fa fp (fit hu0 (by norm_num))
  have hu : |val (a - (a + b - (a + b - a)))| ≤ T * 58 := by rw [vu]; exact (rn _ 29 hu0 (by norm_num)).trans (le_of_eq (by ring))
  have hw0 : |val b - val (a + b - a)| ≤ T * 11 := by have := abs_sub (val b) (val (a + b - a)); linarith only [this, hb, ht]
  obtain ⟨fw, vw, -⟩ := op_sub fb ft (fit hw0 (by norm_num))
  have hw : |val (b - (a + b - a))| ≤ T * 22 := by rw [vw]; exact (rn _ 11 hw0 (by norm_num)).trans (le_of_eq (by ring))
  intro x hx
  simp only [twV, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨fw, fit hw (by norm_num)⟩
  · exact ⟨fu, fit hu (by norm_num)⟩
  · exact ⟨fp, fit hp (by norm_num)⟩
  · exact ⟨ft, fit ht (by norm_num)⟩
  · exact ⟨fs, fit hs (by norm_num)⟩

private theorem small {a : AV} {z Z : ℝ} (ok : c.Ok ρ) (h : a.Holds ρ z Z) (hc : (a.lower c 0).m + (a.lower c 0).e ≤ 2 ^ 1156) :
    |z| ≤ 2 ^ 900 := by
  have H := lower_holds ok (.inr (Nat.zero_le _)) h
  have m := H.m
  have e := H.e
  rw [lower_p, pow_zero, mul_one] at m e
  have hc' : ((a.lower c 0).m : ℝ) + (a.lower c 0).e ≤ 2 ^ 1156 := by exact_mod_cast hc
  have t := mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub z Z) S_pos.le
  refine le_of_mul_le_mul_right ?_ S_pos
  rw [sub_mul] at t
  refine (by linarith only [t, m, e, hc'] : |z| * S ≤ 2 ^ 1156).trans (le_of_eq ?_)
  rw [S_eq, ← pow_add]

theorem stp_good (ok : c.Ok ρ) {as rs : List AV} {xs : List Binary64} {Xs : List ℝ} (h : Goods ρ as xs Xs) {x y : Arg}
    (hr : (Stp.two x y).av c as = some rs) :
    let V := twV (x.get xs) (y.get xs)
    Goods ρ rs V ((x.ideal Xs + y.ideal Xs - val (x.get xs + y.get xs)) :: V.tail.map val) := by
  intro V
  simp only [Stp.av, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
  obtain ⟨a, ha, b, hb, r, hr, hrs⟩ := hr
  split_ifs at hrs with hc
  obtain rfl := Option.some.inj hrs
  obtain ⟨fa, Ha⟩ := arg_good h ha
  obtain ⟨fb, Hb⟩ := arg_good h hb
  have sa := small ok Ha hc.1
  have sb := small ok Hb hc.2
  have mid := tw_fin fa fb sa sb
  obtain ⟨-, fe, vs, vse⟩ := t2s_spec fa fb sa sb
  have hz := addX_holds ok Ha Hb
  obtain ⟨-, hR, hp, -, -, hg⟩ := rnd_holds ok hz hr
  have hS := S_pos
  set A := x.get xs
  set B := y.get xs
  set s := val (A + B)
  have vs' : s = Model.roundAt fmt (val A + val B) := vs
  have vse' : val V.head! = val A + val B - s := by
    have : s + val V.head! = val A + val B := vse
    linarith only [this]
  rw [← vs'] at hR
  have he := hR.e
  rw [hp] at he
  have jk : ∀ v ∈ V.tail, junk.Good ρ v (val v) := fun v hv => by
    obtain ⟨f, b⟩ := mid v hv
    refine ⟨f, ⟨?_, by simp [junk]; positivity, by simp [junk], fun h => absurd h (by simp [junk])⟩⟩
    simp only [junk, pow_zero, mul_one]
    refine (mul_le_mul_of_nonneg_right b hS.le).trans (le_of_eq ?_)
    rw [S_eq, ← pow_add, Nat.cast_pow, Nat.cast_ofNat]
  have tri1 : |s| * S ≤ |s - (x.ideal Xs + y.ideal Xs)| * S + |x.ideal Xs + y.ideal Xs| * S := by
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ hS.le
    simpa using abs_add_le (s - (x.ideal Xs + y.ideal Xs)) (x.ideal Xs + y.ideal Xs)
  have tri2 : |x.ideal Xs + y.ideal Xs| * S ≤ |s - (x.ideal Xs + y.ideal Xs)| * S + |s| * S := by
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ hS.le
    have := abs_add_le (x.ideal Xs + y.ideal Xs - s) s
    rwa [sub_add_cancel, abs_sub_comm] at this
  have grd : (a.addX c b).g < 1074 → ∃ k : ℤ, (val A + val B - s) * 2 ^ (a.addX c b).g = k := fun hg' => by
    have e : r.g = (a.addX c b).g := by rw [hg]; exact min_eq_left hg'.le
    obtain ⟨i, hi⟩ := hR.g (by rw [e]; exact hg')
    rw [e] at hi
    obtain ⟨j, hj⟩ := hz.g hg'
    exact ⟨j - i, by rw [sub_mul, hi, hj]; push_cast; rfl⟩
  refine ⟨⟨fe, ⟨?_, ?_, ?_, fun hg' => ?_⟩⟩, jk _ (by simp [V, twV]), jk _ (by simp [V, twV]), jk _ (by simp [V, twV]), jk _ (by simp [V, twV]),
    ⟨(mid (A + B) (by simp only [twV, List.tail_cons, List.mem_cons, true_or, or_true])).1, ⟨?_, ?_, ?_, hR.g⟩⟩, trivial⟩
  · rw [abs_sub_comm]; exact he
  · dsimp only; rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) hS.le
  · change |val V.head! - _| * S ≤ _
    rw [vse', sub_sub_sub_cancel_right]; exact hz.e
  · change ∃ k : ℤ, val V.head! * _ = k
    rw [vse']
    dsimp only at hg' ⊢
    have h' : (a.addX c b).g < 1074 := by rw [hg] at hg'; omega
    have e : r.g = (a.addX c b).g := by rw [hg]; exact min_eq_left h'.le
    rw [e]; exact grd h'
  · dsimp only; push_cast; linarith only [tri1, he, hz.m]
  · exact sub_mul_le (by linarith only [tri2, he, hz.l]) (mul_nonneg (abs_nonneg _) hS.le)
  · change |s - s| * S ≤ _
    rw [sub_self, abs_zero, zero_mul, Nat.cast_zero, zero_mul]

/-- **The computed bounds hold.** -/
theorem absRunT_good (ok : c.Ok ρ) : ∀ (os : List Stp) {as rs : List AV} {xs : List Binary64} {Xs : List ℝ}, Goods ρ as xs Xs →
    absRunT c os as = some rs → Goods ρ rs (run (flat os) xs) (irunT os xs Xs)
  | [], _, _, _, _, h, hr => by obtain rfl := Option.some.inj hr; exact h
  | .one o :: os, as, rs, xs, Xs, h, hr => by
    simp only [absRunT, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨bs, hb, hr⟩ := hr
    exact absRunT_good ok os (goods_append (op_good ok h o hb) h) hr
  | .two x y :: os, as, rs, xs, Xs, h, hr => by
    simp only [absRunT, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨bs, hb, hr⟩ := hr
    simp only [flat, run_tw, irunT]
    exact absRunT_good ok os (goods_append (stp_good ok h hb) h) hr

/-- What `absRunT` says of the value at index `i`. -/
def chkT (c : Cfg) (os : List Stp) (as : List AV) (i p m l e : Nat) : Bool :=
  match absRunT c os as with
  | none => false
  | some rs => match rs[i]? with
    | none => false
    | some a => a.p == p && decide (a.m ≤ m) && decide (l ≤ a.l) && decide (a.e ≤ e)

theorem chkT_spec {c : Cfg} {ρ : ℝ} (ok : c.Ok ρ) {os : List Stp} {as : List AV} {xs : List Binary64} {Xs : List ℝ} (h : Goods ρ as xs Xs)
    {i p m l e : Nat} (hc : chkT c os as i p m l e = true) :
    Fin64 ((run (flat os) xs).getD i (word 0)) ∧ |(irunT os xs Xs).getD i 0| ≤ m / 2 ^ 256 * ρ ^ p ∧
      l / 2 ^ 256 * ρ ^ p ≤ |(irunT os xs Xs).getD i 0| ∧
      |val ((run (flat os) xs).getD i (word 0)) - (irunT os xs Xs).getD i 0| ≤ e / 2 ^ 256 * ρ ^ p := by
  unfold chkT at hc
  split at hc
  · exact absurd hc (by simp)
  rename_i rs hr
  split at hc
  · exact absurd hc (by simp)
  rename_i a ha
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hp, hm⟩, hl⟩, he⟩ := hc
  obtain ⟨f, H⟩ := goods_nth (absRunT_good ok os h hr) ha
  subst hp
  have hS := S_pos
  have hr := pow_nonneg ok.nonneg a.p
  have m' : (a.m : ℝ) * ρ ^ a.p ≤ m * ρ ^ a.p := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hr
  have l' : (l : ℝ) * ρ ^ a.p ≤ a.l * ρ ^ a.p := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hr
  have e' : (a.e : ℝ) * ρ ^ a.p ≤ e * ρ ^ a.p := mul_le_mul_of_nonneg_right (by exact_mod_cast he) hr
  have q : ∀ n : Nat, (n : ℝ) / 2 ^ 256 * ρ ^ a.p = n * ρ ^ a.p / S := fun n => by rw [S_eq]; ring
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [q, le_div_iff₀ hS]; exact H.m.trans m'
  · rw [q, div_le_iff₀ hS]; exact l'.trans H.l
  · rw [q, le_div_iff₀ hS]; exact H.e.trans e'

end Mathri.IR.SL
