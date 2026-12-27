/-
The ends around a binary64 value that lies between the same two binary32 values as the exact result,
in every rounding mode: `c`, the value rounded to binary32 in the caller's mode, and the neighbour
of `c` on the side of the value (`Mathri.Atan.F32.IN.AnyCr`).
-/
module

public import Mathri.Promise.AnyModeIn
public import Mathri.Atan.Promise
public import Mathri.F32.Cell
import Mathri.F32.EndsX
import Mathri.F32.Ends
import Mathri.F32.InShellSpec
import Mathri.F32.Step
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Atan.F32.IN.AnyCr

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics Mathri.IR Mathri.F64

/-- The ends around the kernel value `v` (`v# 0`), in `[v, ax, ux, x]`. -/
def tailIR : Exp [.f64, .u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "Ends [lo, hi] around v: c = v rounded to float, and the float next to c on the") <|
  .note (.rem "side of v (c is never v).") <|
  .let_ "c" (.rnd (v# 0))
  (.let_ "wc" (.bits (v# 0))
  (.let_ "below" (.lt64 (v# 2) (.ext (v# 1)))
  (.ite (.ult (v# 1) (.word 0x80000000#32))
    (.ite (v# 0)
      (.tcons (.ofBits (.isub (v# 1) (.word 1#32))) (.tcons (v# 2) .tnil))
      (.tcons (v# 2) (.tcons (.ofBits (.iadd (v# 1) (.word 1#32))) .tnil)))
    (.ite (v# 0)
      (.tcons (.ofBits (.iadd (v# 1) (.word 1#32))) (.tcons (v# 2) .tnil))
      (.tcons (v# 2) (.tcons (.ofBits (.isub (v# 1) (.word 1#32))) .tnil))))))

/-! ## The ends around a value in the result's cell -/

private noncomputable abbrev nxt (c : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1)

private noncomputable abbrev prv (c : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1)

/-- The ends next to a positive `c`, `c` rounded from `w` away from zero or towards it. -/
private theorem pos_ends {c : Binary32} {w : ℝ} {away : Prop} [Decidable away] (hc : F32.Fin32 c)
    (c0 : 0 < F32.val c) (c4 : F32.val c ≤ 4) (wm : 1 / 2 ^ 99 ≤ w)
    (hn : ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ w)
    (ha : away → w ≤ F32.val c ∧ ∀ z, F32.Fin32 z → w ≤ F32.val z → F32.val c ≤ F32.val z)
    (ht : ¬ away → F32.val c ≤ w ∧ ∀ z, F32.Fin32 z → F32.val z ≤ w → F32.val z ≤ F32.val c) :
    F32.EnclX (if away then prv c else c) (if away then c else nxt c) w ∧
      F32.Fin32 (if away then prv c else c) ∧ F32.val (if away then prv c else c) ≠ 0 := by
  have w0 : 0 < w := lt_of_lt_of_le (by positivity) wm
  by_cases haw : away
  · simp only [haw, ↓reduceIte]
    obtain ⟨h1, h2⟩ := ha haw
    obtain ⟨fP, P0, lP, -⟩ := F32.prev_spec (.inl ⟨hc, c0⟩)
    have hw : F32.val (prv c) ≤ w := by
      by_contra hlt
      push Not at hlt
      exact absurd (h2 _ fP hlt.le) (not_le.2 (lP hc))
    have hne : F32.val (prv c) ≠ 0 := by
      obtain ⟨f, v⟩ := F32.val32_ofNatBits_normal false 27 0 (by norm_num) (by norm_num)
        (by norm_num)
      have v' : F32.val (ExecFloat.Binary.ofNatBits
          ((if false then 2 ^ 31 else 0) + 27 * 2 ^ 23 + 0) : Binary32) = 1 / 2 ^ 100 := by
        rw [v]; norm_num [zpow_neg]
      obtain ⟨-, -, -, aP⟩ := F32.prev_spec (.inl ⟨hc, c0⟩)
      have := aP _ f (.inr (by
        rw [v']
        exact lt_of_lt_of_le (by norm_num) (wm.trans h1)))
      rw [v'] at this
      exact (lt_of_lt_of_le (by positivity) this).ne'
    refine ⟨F32.enclX_of (F32.encl_prev hc c0 h1 hw) hn (fun _ _ h0 => absurd h0 hne)
      (fun hw' => absurd hw' (not_lt.2 w0.le)), fP, hne⟩
  · simp only [haw, ↓reduceIte]
    obtain ⟨h1, h2⟩ := ht haw
    obtain ⟨a1, a2⟩ := F32.next_spec hc c0
    have h10 : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x41200000 : Binary32) ∧
        F32.val (ExecFloat.Binary.ofNatBits 0x41200000 : Binary32) = 10 := by
      obtain ⟨f, v⟩ := F32.val32_ofNatBits_normal false 130 0x200000 (by norm_num) (by norm_num)
        (by norm_num)
      have e : ((if false then 2 ^ 31 else 0) + 130 * 2 ^ 23 + 0x200000 : ℕ) = 0x41200000 := by simp
      rw [e] at f v
      refine ⟨f, v.trans ?_⟩
      norm_num [zpow_neg]
    obtain ⟨fN, -⟩ := a2 _ h10.1 (by rw [h10.2]; linarith only [c4])
    have lN : F32.val c < F32.val (nxt c) := by
      rcases a1 with a1 | ⟨-, a1⟩
      · rw [a1] at fN; exact absurd fN (by decide)
      · exact a1
    have hw : w ≤ F32.val (nxt c) := by
      by_contra hlt
      push Not at hlt
      exact absurd (h2 _ fN hlt.le) (not_le.2 lN)
    exact ⟨F32.enclX_of (F32.encl_next hc c0 h1 hw) hn
      (fun _ _ h0 => absurd h0 c0.ne') (fun hw' => absurd hw' (not_lt.2 w0.le)), hc, c0.ne'⟩

private theorem enclX_neg {lo hi : Binary32} {w : ℝ} (h : F32.EnclX lo hi w) (w0 : 0 < w)
    (hn : ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ w) (hlf : F32.Fin32 lo) (hl : F32.val lo ≠ 0) :
    F32.EnclX (-hi) (-lo) (-w) := by
  refine F32.enclX_of (F32.encl_neg h.1) (fun z hz e => ?_) (fun h0 => absurd h0 (by linarith only [w0]))
    (fun _ _ e => absurd e ?_)
  · exact hn (-z) (F32.neg_fin hz) (by rw [F32.val_neg hz, e, neg_neg])
  · rw [F32.val_neg hlf]; exact neg_ne_zero.2 hl

/-- A word with the sign bit is the negation. -/
private theorem ofNatBits_neg (n : ℕ) (hn : n < 2 ^ 31) :
    (ExecFloat.Binary.ofNatBits (n + 2 ^ 31) : Binary32) =
      -(ExecFloat.Binary.ofNatBits n : Binary32) := by
  have h := F32.ofNatBits_xor_sign (ExecFloat.Binary.ofNatBits n : Binary32)
  rw [F32.bits_lt32 n (by omega)] at h
  have e : (BitVec.ofNat 32 n ^^^ 0x80000000#32).toNat = n + 2 ^ 31 := by
    have hM : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
    rw [F32.xor_sign_eq_add _ (by omega), BitVec.toNat_add, hM,
      show (0x80000000#32).toNat = 2 ^ 31 from rfl]
    omega
  rw [e] at h
  exact h

/-- A binary32 cell `(g25 n, g25 (n + 1))` holds no binary32 value. -/
theorem notGrid_of_cell {n : ℕ} {a : ℝ} (h1 : F32.g25 n < a) (h2 : a < F32.g25 (n + 1)) :
    ¬ F32.OnGrid a := by
  intro hg
  have dn := F32.roundAt_cell .down n h1 h2
  have up := F32.roundAt_cell .up n h1 h2
  have e : ∀ m, Model.roundAt F32.fmt a m = a := fun m =>
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m
  rw [e] at dn up
  unfold F32.cellSel at dn up
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp only [h] at dn up
  · rw [Nat.sub_zero] at dn; exact h1.ne' dn
  · rw [show n - 1 + 2 = n + 1 by omega] at up; exact h2.ne up

/-- What the ends need of a kernel value `Y` for a result `A`: the same neighbours, `A` no binary32. -/
structure Near (Y A : ℝ) : Prop where
  dn : Model.roundAt F32.fmt Y .down = Model.roundAt F32.fmt A .down
  up : Model.roundAt F32.fmt Y .up = Model.roundAt F32.fmt A .up
  irr : ¬ F32.OnGrid A
  lo : 1 / 2 ^ 99 ≤ A
  hi : A ≤ 4
  pos : 0 < Y
  le : Y ≤ 4

theorem near_of_cell {n : ℕ} {Y A : ℝ} (y1 : F32.g25 n < Y) (y2 : Y < F32.g25 (n + 1))
    (a1 : F32.g25 n < A) (a2 : A < F32.g25 (n + 1)) (lo : 1 / 2 ^ 99 ≤ A) (hi : A ≤ 4)
    (pos : 0 < Y) (le : Y ≤ 4) : Near Y A :=
  ⟨(F32.roundAt_cell .down n y1 y2).trans (F32.roundAt_cell .down n a1 a2).symm,
    (F32.roundAt_cell .up n y1 y2).trans (F32.roundAt_cell .up n a1 a2).symm,
    notGrid_of_cell a1 a2, lo, hi, pos, le⟩

private theorem lt_extF_iff (m : Mode) {v : Binary64} {c : Binary32} (hv : F64.Fin64 v)
    (hc : F32.Fin32 c) :
    v < (ExecFloat.Binary.ofModel (Model.cast FloatFormat.binary32 FloatFormat.binary64
      (ExecFloat.Binary.toModel c) m) : Binary64) ↔ F64.val v < F32.val c := by
  have h : F64.Fin64 (F64.extM m c) ∧ F64.val (F64.extM m c) = F32.val c := by
    rw [F64.extM_eq m hc]; exact F64.ext_spec hc
  rw [← h.2]
  exact F64.lt_iff hv h.1

set_option maxRecDepth 100000 in
/-- **The tail**: around `v = ±Y`, the ends of `±A`. -/
theorem tail_spec (m : Mode) {v : Binary64} (hv : F64.Fin64 v) {Y A : ℝ} (h : Near Y A)
    (neg : Bool) (e : F64.val v = if neg then -Y else Y) (ax ux : BitVec 32) (x : Binary32) :
    F32.EnclX
      (tailIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons v (.cons ax (.cons ux (.cons x .nil))))).1
      (tailIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons v (.cons ax (.cons ux (.cons x .nil))))).2.1
      (if neg then -A else A) := by
  have hY4 := h.le
  have hM : (4 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hvY : |F64.val v| = Y := by
    rw [e]; cases neg <;> simp [abs_of_pos h.pos]
  have hmax : |F64.val v| ≤ F32.maxR := by rw [hvY]; exact hY4.trans hM
  obtain ⟨fz, vz⟩ := Model.cast_finite_roundAt F32.fmt_ieee m hv hmax
  obtain ⟨c, hc⟩ : ∃ c, F64.rndM m v = c := ⟨_, rfl⟩
  have fc : F32.Fin32 c := by
    rw [← hc]; exact (congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans fz
  have vc : F32.val c = Model.roundAt F32.fmt (F64.val v) m := by
    rw [← hc]; unfold F64.rndM F32.val
    exact (ExecFloat.Binary.toReal_ofModel _).trans vz
  -- `r`, the magnitude of `c`: `Y` rounded down or up
  obtain ⟨r, hr, m', hm'⟩ : ∃ r : ℝ, F32.val c = (if neg then -r else r) ∧
      ∃ m', r = Model.roundAt F32.fmt Y m' := by
    cases neg
    · exact ⟨Model.roundAt F32.fmt Y m, by rw [vc, e]; rfl, m, rfl⟩
    · refine ⟨Model.roundAt F32.fmt Y m.negate, ?_, m.negate, rfl⟩
      rw [vc, e]
      exact Model.roundAt_neg F32.fmt Y m
  have hdu : r = Model.roundAt F32.fmt Y .down ∨ r = Model.roundAt F32.fmt Y .up := by
    rw [hm', Model.roundAt_eq_round, Model.roundAt_eq_round, Model.roundAt_eq_round]
    exact round_eq_floor_or_ceil _ Y
  have down : RoundDownPoint (GenericRepresentable binaryRadix (Model.fexpOf F32.fmt)) Y
      (Model.roundAt F32.fmt Y .down) := round_floor_point Y
  have up : RoundUpPoint (GenericRepresentable binaryRadix (Model.fexpOf F32.fmt)) Y
      (Model.roundAt F32.fmt Y .up) := round_ceil_point Y
  have downA : RoundDownPoint (GenericRepresentable binaryRadix (Model.fexpOf F32.fmt)) A
      (Model.roundAt F32.fmt A .down) := round_floor_point A
  have upA : RoundUpPoint (GenericRepresentable binaryRadix (Model.fexpOf F32.fmt)) A
      (Model.roundAt F32.fmt A .up) := round_ceil_point A
  have rep : ∀ z : Binary32, F32.Fin32 z →
      GenericRepresentable binaryRadix (Model.fexpOf F32.fmt) (F32.val z) :=
    fun z hz => (F32.onGrid_iff _).2 (F32.onGrid_val hz)
  have hn : ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ A :=
    fun z hz e => h.irr (e ▸ F32.onGrid_val hz)
  have hYr : Y ≠ r := by
    intro e
    have gr : GenericRepresentable binaryRadix (Model.fexpOf F32.fmt) r := by
      have g0 := rep c fc
      rw [hr] at g0
      cases neg
      · exact g0
      · obtain ⟨a, ex, ea, ha, he⟩ := (F32.onGrid_iff _).1 g0
        refine (F32.onGrid_iff _).2 ⟨-a, ex, ?_, by rwa [abs_neg], he⟩
        change -r = _ at ea
        push_cast; linarith only [ea]
    have g : GenericRepresentable binaryRadix (Model.fexpOf F32.fmt) Y := e ▸ gr
    have d : Model.roundAt F32.fmt Y .down = Y := Model.roundAt_of_genericFormat F32.fmt g .down
    have u : Model.roundAt F32.fmt Y .up = Y := Model.roundAt_of_genericFormat F32.fmt g .up
    rw [h.dn] at d; rw [h.up] at u
    have : A = Y := le_antisymm (upA.2.1.trans u.le) (d ▸ downA.2.1)
    exact h.irr (this ▸ (F32.onGrid_iff _).1 g)
  -- away from zero: `r` is `A` rounded up
  have hup : Y < r → A ≤ r ∧ r = Model.roundAt F32.fmt A .up := by
    intro hlt
    have : r = Model.roundAt F32.fmt Y .up := by
      rcases hdu with h | h
      · have := down.2.1; linarith only [this, h, hlt]
      · exact h
    rw [this, h.up]; exact ⟨upA.2.1, rfl⟩
  have hdn : ¬ Y < r → r ≤ A ∧ r = Model.roundAt F32.fmt A .down := by
    intro hlt
    rw [not_lt] at hlt
    have : r = Model.roundAt F32.fmt Y .down := by
      rcases hdu with h | h
      · exact h
      · have hrY : r = Y := le_antisymm hlt (h ▸ up.2.1)
        have g : GenericRepresentable binaryRadix (Model.fexpOf F32.fmt) Y := by
          rw [← hrY, h]; exact up.1
        exact le_antisymm (hrY ▸ down.2.2 _ g le_rfl) (hlt.trans_eq' (by rfl) |> fun _ => by
          have := down.2.2 _ g le_rfl; have := down.2.1; linarith only [this, ‹Y ≤ _›, hrY])
    rw [this, h.dn]; exact ⟨downA.2.1, rfl⟩
  have rpos : 0 < r := by
    have a0 : F32.OnGrid (1 / 2 ^ 99 : ℝ) := ⟨1, -99, by norm_num [zpow_neg], by norm_num, by norm_num⟩
    have g := (F32.onGrid_iff _).2 a0
    have : (1 : ℝ) / 2 ^ 99 ≤ Model.roundAt F32.fmt A .down := downA.2.2 _ g h.lo
    have h2 : Model.roundAt F32.fmt A .down ≤ r := by
      by_cases hlt : Y < r
      · have := (hup hlt).1; have := downA.2.1; linarith
      · exact (hdn hlt).2.ge
    exact lt_of_lt_of_le (by positivity) (this.trans h2)
  have r4 : r ≤ 4 := by
    have g4 : F32.OnGrid (4 : ℝ) := ⟨1, 2, by norm_num, by norm_num, by norm_num⟩
    rw [hm', ← Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 g4) m']
    exact Model.roundAt_mono F32.fmt h.le m'
  obtain ⟨c', hc'⟩ : ∃ c' : Binary32, c' = if neg then -c else c := ⟨_, rfl⟩
  have fc' : F32.Fin32 c' := by
    rw [hc']; cases neg
    · exact fc
    · exact F32.neg_fin fc
  have vc' : F32.val c' = r := by
    rw [hc']; cases neg
    · exact hr
    · change F32.val (-c) = r
      rw [F32.val_neg fc, hr]; exact neg_neg r
  have ha : Y < r → A ≤ F32.val c' ∧ ∀ z, F32.Fin32 z → A ≤ F32.val z → F32.val c' ≤ F32.val z := by
    intro hlt
    obtain ⟨h1, h2⟩ := hup hlt
    rw [vc']
    exact ⟨h1, fun z hz hz' => h2.trans_le (upA.2.2 _ (rep z hz) hz')⟩
  have ht : ¬ Y < r → F32.val c' ≤ A ∧ ∀ z, F32.Fin32 z → F32.val z ≤ A → F32.val z ≤ F32.val c' := by
    intro hlt
    obtain ⟨h1, h2⟩ := hdn hlt
    rw [vc']
    exact ⟨h1, fun z hz hz' => (downA.2.2 _ (rep z hz) hz').trans_eq h2.symm⟩
  obtain ⟨P, lf, l0⟩ := pos_ends (away := Y < r) fc' (vc' ▸ rpos) (vc' ▸ r4) h.lo hn ha ht
  obtain ⟨w0, w1⟩ := F32.word_pos fc' (vc' ▸ rpos)
  have wlt := F32.bits32_lt c'
  have below : F64.val v < F32.val c ↔ (if neg then r < Y else Y < r) := by
    rw [e, hr]; cases neg
    · simp
    · simp
  -- the words
  have vpos : 0 < F32.val c' := vc' ▸ rpos
  have sw : ∀ d : ℕ, d < 2 ^ 31 → (ExecFloat.Binary.ofNatBits (d + 2 ^ 31) : Binary32) =
      -(ExecFloat.Binary.ofNatBits d) := ofNatBits_neg
  obtain ⟨w, hw⟩ : ∃ w, ExecFloat.Binary.toNatBits c' = w := ⟨_, rfl⟩
  rw [hw] at w0 w1
  have hwc : ExecFloat.Binary.toNatBits c = if neg then w + 2 ^ 31 else w := by
    cases neg
    · rw [← hw, hc']; rfl
    · have : c = -c' := by
        rw [hc']; change c = -(-c)
        rw [← F32.ofNatBits_xor_sign (-c), ← F32.ofNatBits_xor_sign c]
        rw [F32.bits_lt32 _ (BitVec.isLt _)]
        simp [BitVec.xor_assoc]
        rw [show ExecFloat.Binary.toNatBits c % 4294967296 = ExecFloat.Binary.toNatBits c from
          Nat.mod_eq_of_lt (F32.bits32_lt c), ExecFloat.Binary.ofNatBits_toNatBits]
      rw [ite_eq_left rfl, this, ← F32.ofNatBits_xor_sign c', F32.bits_lt32 _ (BitVec.isLt _), hw,
        F32.xor_sign_eq_add _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_add,
        BitVec.toNat_ofNat, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
      omega
  have ec' : ExecFloat.Binary.ofNatBits w = c' := by
    rw [← hw]; exact ExecFloat.Binary.ofNatBits_toNatBits _
  have low : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) < 0x80000000#32) ↔ neg = false := by
    rw [hwc, BitVec.lt_def, BitVec.toNat_ofNat, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
    cases neg
    · simp; omega
    · simp; omega
  have step : ∀ d : ℕ, d < 2 ^ 32 → (BitVec.ofNat 32 d + 1#32).toNat = (d + 1) % 2 ^ 32 := by
    intro d hd; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have stm : ∀ d : ℕ, 0 < d → d < 2 ^ 32 → (BitVec.ofNat 32 d - 1#32).toNat = d - 1 := by
    intro d h0 hd
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have lt' : v < (ExecFloat.Binary.ofModel (Model.cast FloatFormat.binary32 FloatFormat.binary64
      (ExecFloat.Binary.toModel c) m) : Binary64) ↔ (if neg then r < Y else Y < r) :=
    (lt_extF_iff m hv fc).trans below
  have hc2 : (ExecFloat.Binary.ofModel (Model.cast FloatFormat.binary64 FloatFormat.binary32
      (ExecFloat.Binary.toModel v) m) : Binary32) = c := hc
  simp only [tailIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rw [hc2]
  simp only [lt']
  have c31 : (0x80000000#32).toNat = 2 ^ 31 := rfl
  have lowp : (BitVec.ofNat 32 w).toNat < (0x80000000#32).toNat := by
    rw [BitVec.toNat_ofNat, c31]; omega
  have lown : ¬ (BitVec.ofNat 32 (w + 2 ^ 31)).toNat < (0x80000000#32).toNat := by
    rw [BitVec.toNat_ofNat, c31]; omega
  cases neg
  · have hwc' : ExecFloat.Binary.toNatBits c = w := hwc
    have ec : c = c' := by rw [hc']; rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hwc', lowp]
    by_cases hlt : Y < r
    · simp only [hlt, ↓reduceIte] at P ⊢
      rw [stm w w0 (by omega), ec]
      unfold prv at P; rwa [hw] at P
    · simp only [hlt, ↓reduceIte] at P ⊢
      rw [step w (by omega), show (w + 1) % 2 ^ 32 = w + 1 by omega, ec]
      unfold nxt at P; rwa [hw] at P
  · have hwc' : ExecFloat.Binary.toNatBits c = w + 2 ^ 31 := hwc
    have ec : c = -c' := by
      rw [← ec', ← sw w (by omega), ← hwc']; exact (ExecFloat.Binary.ofNatBits_toNatBits _).symm
    simp only [↓reduceIte, hwc', lown]
    have neg' : ∀ lo hi : Binary32, F32.EnclX lo hi A → F32.Fin32 lo → F32.val lo ≠ 0 →
        F32.EnclX (-hi) (-lo) (-A) := fun lo hi e f z =>
      enclX_neg e (lt_of_lt_of_le (by positivity) h.lo) hn f z
    by_cases hlt : r < Y
    · have hlt' : ¬ Y < r := not_lt.2 hlt.le
      simp only [hlt, ↓reduceIte]
      simp only [hlt', ↓reduceIte] at P lf l0
      have := neg' _ _ P lf l0
      rw [step _ (by omega), show (w + 2 ^ 31 + 1) % 2 ^ 32 = (w + 1) + 2 ^ 31 by omega,
        sw (w + 1) (by omega), ec]
      unfold nxt at this; rwa [hw] at this
    · simp only [hlt, ↓reduceIte]
      by_cases hyr : Y < r
      · simp only [hyr, ↓reduceIte] at P lf l0
        have := neg' _ _ P lf l0
        rw [stm _ (by omega) (by omega), show w + 2 ^ 31 - 1 = (w - 1) + 2 ^ 31 by omega,
          sw (w - 1) (by omega), ec]
        unfold prv at this; rwa [hw] at this
      · exact (hYr (le_antisymm (not_lt.1 hlt) (not_lt.1 hyr))).elim

end Mathri.Atan.F32.IN.AnyCr
