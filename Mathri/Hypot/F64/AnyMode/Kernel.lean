/-
The kernel of `Mathri.Hypot.F64.AnyMode.Fn` in any rounding mode: `h + l` is within `2^-88` of
`√(a² + b²)` relatively (`anKer_near`), for `2^-400 ≤ a ≤ 2^500` and `a·2^-29 ≤ b ≤ a`.
-/
module

public import Mathri.Hypot.F64.AnyMode.Fn
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.Err
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The kernel -/

private theorem err_le (m : Mode) {z B : ℝ} (hz : |z| ≤ B) :
    |Model.roundAt fmt z m - z| ≤ 2 * u * B + 2 * η :=
  (roundAtM_err m z).trans (by
    have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 2 * u)
    linarith only [this])

/-- One rounding, its absolute error at most `δ`. -/
private theorem step (m : Mode) {z B δ : ℝ} (hz : |z| ≤ B) (h : 2 * u * B + 2 * η ≤ δ) :
    |Model.roundAt fmt z m - z| ≤ δ :=
  (err_le m hz).trans h

/-- The errors of the kernel's roundings, relative to `S = a² + b²`. -/
private theorem unit_bounds {S : ℝ} (hS : 1 / 2 ^ 800 ≤ S) :
    2 * η ≤ S / 2 ^ 200 ∧ 2 * u = 1 / 2 ^ 52 := by
  refine ⟨?_, by unfold u; norm_num⟩
  have : 2 * η ≤ 1 / 2 ^ 800 / 2 ^ 200 := by unfold η; norm_num
  exact this.trans (div_le_div_of_nonneg_right hS (by positivity))

/-- **`h + l` in any mode**: within `2^-88` of `√(a² + b²)`. -/
theorem anKer_near (m : Mode) {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B)
    (ha0 : 1 / 2 ^ 400 ≤ val A) (ha1 : val A ≤ 2 ^ 500) (hb0 : val A / 2 ^ 29 ≤ val B)
    (hb1 : val B ≤ val A) :
    Fin64 (anKer m A B).1 ∧ Fin64 (anKer m A B).2 ∧
      |val (anKer m A B).1 + val (anKer m A B).2 - Real.sqrt (val A ^ 2 + val B ^ 2)| ≤
        1 / 2 ^ 88 * Real.sqrt (val A ^ 2 + val B ^ 2) ∧
      |val (anKer m A B).2| ≤ 1 / 2 ^ 40 * Real.sqrt (val A ^ 2 + val B ^ 2) := by
  set a := val A with haA
  set b := val B with hbB
  have ga : OnGrid a := onGrid_val fA
  have gb : OnGrid b := onGrid_val fB
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) ha0
  have b0' : 1 / 2 ^ 429 ≤ b := by
    refine le_trans ?_ hb0
    rw [show (1 : ℝ) / 2 ^ 429 = 1 / 2 ^ 400 / 2 ^ 29 by norm_num]
    exact div_le_div_of_nonneg_right ha0 (by positivity)
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) b0'
  set S := a ^ 2 + b ^ 2 with hSd
  have haS : a * a ≤ S := by rw [hSd, ← sq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hbb : b * b ≤ a * a := mul_le_mul hb1 hb1 b0.le a0.le
  have hbS : b * b ≤ S := hbb.trans haS
  have hS0 : 1 / 2 ^ 800 ≤ S := by
    have := mul_le_mul ha0 ha0 (by positivity) a0.le
    rw [show (1 : ℝ) / 2 ^ 400 * (1 / 2 ^ 400) = 1 / 2 ^ 800 by norm_num] at this
    exact this.trans haS
  have hS1 : S ≤ 2 ^ 1001 := by
    have h1 := mul_le_mul ha1 ha1 a0.le (by positivity)
    have h2 : S ≤ 2 * (a * a) := by rw [hSd, sq, sq]; linarith only [hbb]
    have e : (2 : ℝ) ^ 1001 = 2 * (2 ^ 500 * 2 ^ 500) := by
      rw [← pow_add, ← pow_succ']
    rw [e]; exact h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have Sp : 0 < S := lt_of_lt_of_le (by positivity) hS0
  have big : (2 : ℝ) ^ 1001 * 8 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add,
      show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have cap : ∀ z : ℝ, |z| ≤ 8 * S → |z| ≤ 2 ^ (1023 : ℤ) := fun z hz =>
    hz.trans (by linarith only [hS1, big])
  obtain ⟨hη, hu⟩ := unit_bounds hS0
  have rnd : ∀ {z c d : ℝ}, |z| ≤ c * S → (c / 2 ^ 52 + 1 / 2 ^ 200) * S ≤ d →
      |Model.roundAt fmt z m - z| ≤ d := fun {z c d} hz h => by
    refine step m hz (le_trans ?_ h)
    rw [hu]; linarith only [hη]
  -- the squares and their errors
  have sq_abs : ∀ {t : ℝ}, 0 ≤ t → |t| = t := fun h => abs_of_nonneg h
  have haa : |a * a| ≤ 1 * S := by rw [sq_abs (mul_self_nonneg a), one_mul]; exact haS
  have hbbS : |b * b| ≤ 1 * S := by rw [sq_abs (mul_self_nonneg b), one_mul]; exact hbS
  have twoprod : ∀ {X : Binary64}, Fin64 X → 1 / 2 ^ 429 ≤ val X → |val X * val X| ≤ 1 * S →
      Fin64 (ExecFloat.Binary.mul X X m) ∧
        Fin64 (ExecFloat.Binary.fma X X (-ExecFloat.Binary.mul X X m) m) ∧
        val (ExecFloat.Binary.fma X X (-ExecFloat.Binary.mul X X m) m) =
          val X * val X - val (ExecFloat.Binary.mul X X m) ∧
        |val (ExecFloat.Binary.mul X X m) - val X * val X| ≤ 2 / 2 ^ 52 * S := by
    intro X fX hX hXS
    obtain ⟨fp, vp⟩ := mulM_spec m fX fX (cap _ (hXS.trans (by linarith only [Sp])))
    have ep := rnd (d := 2 / 2 ^ 52 * S) hXS (by linarith only [Sp])
    rw [← vp] at ep
    have X0 : 0 < val X := lt_of_lt_of_le (by positivity) hX
    have hX' : (2 : ℝ) ^ (-429 : ℤ) ≤ |val X| := by
      rw [abs_of_pos X0, show (2 : ℝ) ^ (-429 : ℤ) = 1 / 2 ^ 429 by norm_num]; exact hX
    have gr := mul_err_onGridM m (onGrid_val fX) (onGrid_val fX) hX' hX' (by norm_num)
    rw [← vp] at gr
    have gr' := onGrid_neg gr
    rw [neg_sub] at gr'
    have hr : |val X * val X + val (-ExecFloat.Binary.mul X X m)| ≤ 2 ^ (1023 : ℤ) := by
      rw [val_neg fp, ← sub_eq_add_neg, abs_sub_comm]
      exact cap _ (ep.trans (by linarith only [Sp]))
    obtain ⟨fe, ve⟩ := fmaM_val m fX fX (neg_fin fp) hr
    rw [val_neg fp, ← sub_eq_add_neg, roundAtM_of_onGrid m gr'] at ve
    exact ⟨fp, fe, ve, ep⟩
  have ha429 : 1 / 2 ^ 429 ≤ a := le_trans (by
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
        ha0
  obtain ⟨fp, fpe, vpe, ep⟩ := twoprod fA ha429 haa
  obtain ⟨fq, fqe, vqe, eq'⟩ := twoprod fB b0' hbbS
  unfold anKer
  dsimp only
  set p := ExecFloat.Binary.mul A A m with hpd
  set pe := ExecFloat.Binary.fma A A (-p) m with hped
  set q := ExecFloat.Binary.mul B B m with hqd
  set qe := ExecFloat.Binary.fma B B (-q) m with hqed
  rw [← haA] at vpe ep
  rw [← hbB] at vqe eq'
  have vp : val p = Model.roundAt fmt (a * a) m :=
    (mulM_spec m fA fA (cap _ (haa.trans (by linarith only [Sp])))).2
  have vq : val q = Model.roundAt fmt (b * b) m :=
    (mulM_spec m fB fB (cap _ (hbbS.trans (by linarith only [Sp])))).2
  clear_value p q pe qe S
  have hqp : val q ≤ val p := by rw [vp, vq]; exact Model.roundAt_mono fmt hbb m
  have q0 : 0 ≤ val q := by
    have := Model.roundAt_mono fmt (mul_self_nonneg b) m
    rwa [Model.roundAt_zero fmt m, ← vq] at this
  have p0 : 0 ≤ val p := q0.trans hqp
  have hpe : |val pe| ≤ 2 / 2 ^ 52 * S := by rw [vpe, abs_sub_comm]; exact ep
  have hqe : |val qe| ≤ 2 / 2 ^ 52 * S := by rw [vqe, abs_sub_comm]; exact eq'
  have hSeq : S = val p + val q + val pe + val qe := by rw [vpe, vqe, hSd]; ring
  have hpq : |val p + val q| ≤ 2 * S := by
    have h1 := (abs_le.1 hpe).1
    have h2 := (abs_le.1 hqe).1
    rw [abs_of_nonneg (add_nonneg p0 q0)]; linarith only [hSeq, h1, h2, Sp]
  obtain ⟨fs, vs⟩ := addM_spec m fp fq (cap _ (hpq.trans (by linarith only [Sp])))
  have es := rnd (d := 3 / 2 ^ 52 * S) hpq (by linarith only [Sp])
  rw [← vs] at es
  set s := ExecFloat.Binary.add p q m with hsd
  clear_value s
  have hsabs : |val s| ≤ 3 * S := by
    have h := abs_sub_abs_le_abs_sub (val s) (val p + val q)
    linarith only [h, es, hpq, Sp]
  -- `s - p` is exact
  have hp1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val p| := by
    have g : OnGrid ((2 : ℝ) ^ (-800 : ℤ)) := by
      simpa using onGrid_of_int 1 (-800) (by norm_num) (by norm_num)
    have h : (2 : ℝ) ^ (-800 : ℤ) ≤ a * a := by
      have := mul_le_mul ha0 ha0 (by positivity) a0.le
      rw [show (1 : ℝ) / 2 ^ 400 * (1 / 2 ^ 400) = 2 ^ (-800 : ℤ) by norm_num] at this
      exact this
    have := Model.roundAt_mono fmt h m
    rw [roundAtM_of_onGrid m g, ← vp] at this
    rw [abs_of_nonneg p0]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans this
  have gsp : OnGrid (val s - val p) := by
    have := onGrid_neg (f2s_first_onGrid m (onGrid_val fp) (onGrid_val fq)
      (by rw [abs_of_nonneg p0, abs_of_nonneg q0]; exact hqp) hp1000)
    rwa [neg_sub, ← vs] at this
  have hsp : |val s - val p| ≤ 5 * S := by
    have h := abs_sub (val s) (val p)
    have h' : |val p| ≤ |val p + val q| := by
      rw [abs_of_nonneg p0, abs_of_nonneg (add_nonneg p0 q0)]; linarith only [q0]
    linarith only [h, h', hsabs, hpq, Sp]
  obtain ⟨fsp, vsp⟩ := subM_spec m fs fp (cap _ (hsp.trans (by linarith only [Sp])))
  rw [roundAtM_of_onGrid m gsp] at vsp
  set sp := ExecFloat.Binary.sub s p m with hspd
  clear_value sp
  have hqsp : |val q - val sp| ≤ 3 / 2 ^ 52 * S := by
    rw [vsp, show val q - (val s - val p) = -(val s - (val p + val q)) by ring, abs_neg]; exact es
  obtain ⟨fse, vse⟩ := subM_spec m fq fsp (cap _ (hqsp.trans (by linarith only [Sp])))
  have ese := rnd (c := 3 / 2 ^ 52) (d := 1 / 2 ^ 100 * S) hqsp (by linarith only [Sp])
  rw [← vse] at ese
  set se := ExecFloat.Binary.sub q sp m with hsed
  clear_value se
  -- the root
  have s0 : 0 ≤ val s := by
    have := Model.roundAt_mono fmt (add_nonneg p0 q0) m
    rwa [Model.roundAt_zero fmt m, ← vs] at this
  set y := Real.sqrt S with hyd
  have y0 : 0 < y := Real.sqrt_pos.2 Sp
  have yy : y ^ 2 = S := Real.sq_sqrt Sp.le
  have hy400 : 1 / 2 ^ 400 ≤ y := by
    rw [hyd, show (1 : ℝ) / 2 ^ 400 = Real.sqrt (1 / 2 ^ 800) by
      rw [show (1 : ℝ) / 2 ^ 800 = (1 / 2 ^ 400) ^ 2 by rw [div_pow, one_pow, ← pow_mul],
        Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hS0
  have hy501 : y ≤ 2 ^ 501 := by
    rw [hyd, Real.sqrt_le_left (by positivity), ← pow_mul]
    exact hS1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hηy : 2 * η ≤ y / 2 ^ 200 := by
    have : 2 * η ≤ 1 / 2 ^ 400 / 2 ^ 200 := by unfold η; norm_num
    exact this.trans (div_le_div_of_nonneg_right hy400 (by positivity))
  have hsS : |val s - S| ≤ 8 / 2 ^ 52 * S := by
    have e : val s - S = (val s - (val p + val q)) - val pe - val qe := by rw [hSeq]; ring
    have h1 := abs_sub (val s - (val p + val q) - val pe) (val qe)
    have h2 := abs_sub (val s - (val p + val q)) (val pe)
    rw [e]; linarith only [h1, h2, es, hpe, hqe, Sp]
  have hrs : |Real.sqrt (val s) - y| ≤ 8 / 2 ^ 52 * y := by
    have h1 : (Real.sqrt (val s) - y) * (Real.sqrt (val s) + y) = val s - S := by
      linear_combination Real.sq_sqrt s0 - yy
    have h2 : |Real.sqrt (val s) - y| * y ≤ |val s - S| := by
      rw [← h1, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) y0.le)]
      exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    refine le_of_mul_le_mul_right (h2.trans (hsS.trans (le_of_eq ?_))) y0
    rw [← yy]; ring
  have hrsabs : |Real.sqrt (val s)| ≤ 2 * y := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [(abs_le.1 hrs).2, y0]
  obtain ⟨fh, vh⟩ := sqrtM_spec m fs s0
  have eh0 := step m hrsabs (δ := 3 / 2 ^ 52 * y) (by rw [hu]; linarith only [hηy, y0])
  rw [← vh] at eh0
  set h := ExecFloat.Binary.sqrt s m with hhd
  clear_value h y
  have hhy : |val h - y| ≤ 11 / 2 ^ 52 * y := by
    have := abs_sub_le (val h) (Real.sqrt (val s)) y
    linarith only [this, eh0, hrs]
  obtain ⟨hh1, hh2⟩ := abs_le.1 hhy
  have hh0 : 99 / 100 * y ≤ val h := by linarith only [hh1, y0]
  have hh3 : val h ≤ 101 / 100 * y := by linarith only [hh2, y0]
  have hhp : 0 < val h := lt_of_lt_of_le (by positivity) hh0
  have hhS : |val h * val h - S| ≤ 24 / 2 ^ 52 * S := by
    have e : val h * val h - S = (val h - y) * (val h + y) := by rw [← yy]; ring
    rw [e, abs_mul, abs_of_nonneg (add_nonneg hhp.le y0.le), ← yy]
    have := mul_le_mul hhy (show val h + y ≤ 201 / 100 * y by linarith only [hh3])
      (add_nonneg hhp.le y0.le) (by positivity)
    linarith only [this, mul_nonneg y0.le y0.le]
  have hsh : |-val h * val h + val s| ≤ 32 / 2 ^ 52 * S := by
    have e : -val h * val h + val s = (val s - S) - (val h * val h - S) := by ring
    rw [e]; exact (abs_sub _ _).trans (by linarith only [hsS, hhS])
  have nh : val (-h) = -val h := val_neg fh
  obtain ⟨fd, vd⟩ := fmaM_val m (neg_fin fh) fh fs (by
    rw [nh]; exact cap _ (hsh.trans (by linarith only [Sp])))
  rw [nh] at vd
  have ed := rnd (c := 32 / 2 ^ 52) (d := 1 / 2 ^ 96 * S) hsh (by linarith only [Sp])
  rw [← vd] at ed
  set d := ExecFloat.Binary.fma (-h) h s m with hdd
  clear_value d
  have hpeqe : |val pe + val qe| ≤ 4 / 2 ^ 52 * S :=
    (abs_add_le _ _).trans (by linarith only [hpe, hqe])
  obtain ⟨fw, vw⟩ := addM_spec m fpe fqe (cap _ (hpeqe.trans (by linarith only [Sp])))
  have ew := rnd (c := 4 / 2 ^ 52) (d := 1 / 2 ^ 100 * S) hpeqe (by linarith only [Sp])
  rw [← vw] at ew
  set w := ExecFloat.Binary.add pe qe m with hwd
  clear_value w
  have hse : |val se| ≤ 4 / 2 ^ 52 * S := by
    have h := abs_sub_abs_le_abs_sub (val se) (val q - val sp)
    linarith only [h, ese, hqsp, Sp]
  have hwa : |val w| ≤ 5 / 2 ^ 52 * S := by
    have h := abs_sub_abs_le_abs_sub (val w) (val pe + val qe)
    linarith only [h, ew, hpeqe, Sp]
  have hsew : |val se + val w| ≤ 9 / 2 ^ 52 * S := (abs_add_le _ _).trans (by linarith only [hse,
      hwa])
  obtain ⟨ft, vt⟩ := addM_spec m fse fw (cap _ (hsew.trans (by linarith only [Sp])))
  have et := rnd (c := 9 / 2 ^ 52) (d := 1 / 2 ^ 99 * S) hsew (by linarith only [Sp])
  rw [← vt] at et
  set t := ExecFloat.Binary.add se w m with htd
  clear_value t
  have hda : |val d| ≤ 33 / 2 ^ 52 * S := by
    have h := abs_sub_abs_le_abs_sub (val d) (-val h * val h + val s)
    linarith only [h, ed, hsh, Sp]
  have hta : |val t| ≤ 10 / 2 ^ 52 * S := by
    have h := abs_sub_abs_le_abs_sub (val t) (val se + val w)
    linarith only [h, et, hsew, Sp]
  have hdt : |val d + val t| ≤ 43 / 2 ^ 52 * S := (abs_add_le _ _).trans (by linarith only [hda,
      hta])
  obtain ⟨fl, vl⟩ := addM_spec m fd ft (cap _ (hdt.trans (by linarith only [Sp])))
  have el := rnd (c := 43 / 2 ^ 52) (d := 1 / 2 ^ 95 * S) hdt (by linarith only [Sp])
  rw [← vl] at el
  set lo := ExecFloat.Binary.add d t m with hlod
  clear_value lo
  -- `ρ = S - h²`
  set ρ := S - val h * val h with hρd
  clear_value ρ
  have hρ : |ρ| ≤ 24 / 2 ^ 52 * S := by rw [hρd, abs_sub_comm]; exact hhS
  have hloρ : |val lo - ρ| ≤ 1 / 2 ^ 94 * S := by
    have e : val lo - ρ = (val lo - (val d + val t)) + (val d - (-val h * val h + val s)) +
        (val t - (val se + val w)) + (val se - (val q - val sp)) + (val w - (val pe + val qe)) := by
      rw [hρd, hSeq, vsp]; ring
    have k : ∀ v1 v2 v3 v4 v5 : ℝ, |v1 + v2 + v3 + v4 + v5| ≤ |v1| + |v2| + |v3| + |v4| + |v5| :=
      fun v1 v2 v3 v4 v5 => by
        linarith only [abs_add_le (v1 + v2 + v3 + v4) v5, abs_add_le (v1 + v2 + v3) v4,
          abs_add_le (v1 + v2) v3, abs_add_le v1 v2]
    rw [e]
    exact (k _ _ _ _ _).trans (by linarith only [el, ed, et, ese, ew, Sp])
  have hlo : |val lo| ≤ 25 / 2 ^ 52 * S := by
    have h := abs_sub_abs_le_abs_sub (val lo) ρ
    linarith only [h, hloρ, hρ, Sp]
  -- the division
  obtain ⟨f2h, v2h⟩ := addM_spec m fh fh (by
    rw [abs_of_nonneg (add_nonneg hhp.le hhp.le)]
    have : y ≤ 2 ^ (1020 : ℤ) := hy501.trans (by
      rw [show (2 : ℝ) ^ (1020 : ℤ) = 2 ^ 1020 from zpow_natCast 2 1020]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num))
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 8 * 2 ^ (1020 : ℤ) by
      rw [show (1023 : ℤ) = 3 + 1020 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
    generalize (2 : ℝ) ^ (1020 : ℤ) = T at this ⊢
    linarith only [this, hh3, y0])
  rw [← two_mul, roundAtM_of_onGrid m (onGrid_two_mul (onGrid_val fh))] at v2h
  set h2 := ExecFloat.Binary.add h h m with h2d
  clear_value h2
  have h2p : 0 < val h2 := by rw [v2h]; exact mul_pos two_pos hhp
  have hquo : |val lo / val h2| ≤ 13 / 2 ^ 52 * y := by
    rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p, v2h]
    refine hlo.trans ?_
    have := mul_le_mul_of_nonneg_left hh0 (show (0 : ℝ) ≤ 26 / 2 ^ 52 * y by positivity)
    rw [← yy]
    linarith only [this, mul_nonneg y0.le y0.le]
  obtain ⟨fll, vll⟩ := divM_spec m fl f2h h2p.ne' (by
    refine hquo.trans (le_trans (b := y) (by linarith only [y0]) (hy501.trans ?_))
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have ell := step m hquo (δ := 1 / 2 ^ 95 * y) (by rw [hu]; linarith only [hηy, y0])
  rw [← vll] at ell
  set l := ExecFloat.Binary.div lo h2 m with hld
  clear_value l
  refine ⟨fh, fll, ?_, ?_⟩
  swap
  · have h := abs_sub_abs_le_abs_sub (val l) (val lo / val h2)
    linarith only [h, ell, hquo, y0]
  have hy' : y - val h = ρ / (y + val h) := by
    rw [eq_div_iff (add_pos y0 hhp).ne', hρd, ← yy]; ring
  have e1 : |val lo / val h2 - ρ / val h2| ≤ 1 / 2 ^ 94 * y := by
    rw [← sub_div, abs_div, abs_of_pos h2p, div_le_iff₀ h2p, v2h]
    refine hloρ.trans ?_
    have := mul_le_mul_of_nonneg_left hh0 (show (0 : ℝ) ≤ 2 / 2 ^ 94 * y by positivity)
    rw [← yy]
    linarith only [this, mul_nonneg y0.le y0.le]
  have e2 : |ρ / val h2 - ρ / (y + val h)| ≤ 1 / 2 ^ 90 * y := by
    have e : ρ / val h2 - ρ / (y + val h) = (y - val h) * (ρ / (val h2 * (y + val h))) := by
      rw [v2h, div_sub_div _ _ (mul_pos two_pos hhp).ne' (add_pos y0 hhp).ne', mul_div_assoc']
      congr 1; ring
    have hden : 0 < val h2 * (y + val h) := mul_pos h2p (add_pos y0 hhp)
    have k1 : |y - val h| ≤ 11 / 2 ^ 52 * y := by rw [abs_sub_comm]; exact hhy
    have k2 : |ρ / (val h2 * (y + val h))| ≤ 24 / 2 ^ 52 := by
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, v2h]
      refine hρ.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := mul_le_mul (show y ≤ 2 * val h by linarith only [hh0, y0])
        (le_add_of_nonneg_right hhp.le : y ≤ y + val h) y0.le (by linarith only [hhp])
      rwa [← sq, yy] at this
    rw [e, abs_mul]
    refine (mul_le_mul k1 k2 (abs_nonneg _) (by positivity)).trans ?_
    linarith only [y0]
  have e3 : val h + val l - y = (val l - val lo / val h2) + (val lo / val h2 - ρ / val h2) +
      (ρ / val h2 - ρ / (y + val h)) := by
    rw [← hy']; ring
  rw [e3]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  linarith only [ell, e1, e2, y0]

end Mathri.Hypot.F64.AnyMode
