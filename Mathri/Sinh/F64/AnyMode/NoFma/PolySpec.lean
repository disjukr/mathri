/-
The error of the double-double of `Mathri.Sinh.shaPoly` in every rounding mode: within `25·2^-65` of
`sinh a` relatively up to `3/8`, within `50·2^-65` up to `1/2` (`shaPoly_spec`).
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.PolyFn
public import Mathri.F64.Mode
import Mathri.Sinh.F64.AnyMode.NoFma.PolyOps
import Mathri.Sinh.F64.AnyMode.NoFma.PolyReal
import Mathri.Sinh.F64.AnyMode.NoFma.PolyAl
import Mathri.Sinh.F64.AnyMode.NoFma.PolyCube
import Mathri.Sinh.F64.AnyMode.NoFma.PolyTerms
import Mathri.F64.Err
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Sinh

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.NoFma Finset
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

open Poly

/-- **The double-double of `sinh a`** for `2^-26 ≤ a ≤ 1/2`. -/
theorem shaPoly_spec (m : Mode) {a : Binary64} (ha : Fin64 a) (h1 : 1 / 2 ^ 26 ≤ val a)
    (h2 : val a ≤ 1 / 2) :
    Fin64 (shaPoly m a).1 ∧ Fin64 (shaPoly m a).2 ∧
      |val (shaPoly m a).1 + val (shaPoly m a).2 - Real.sinh (val a)| ≤
        val a * (1 / 2 ^ 52 * (9 * (val a ^ 2) ^ 2 / 120 + val a ^ 2 / 300) + 3 / 2 ^ 65) ∧
      |val (shaPoly m a).2| ≤ val a / 1000 ∧ val a / 2 ≤ val (shaPoly m a).1 ∧
      val (shaPoly m a).1 ≤ 2 * val a := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by positivity) h1
  set A2 := val a ^ 2 with hA2
  clear_value A2
  have A0 : 0 ≤ A2 := hA2 ▸ sq_nonneg _
  have A1 : A2 ≤ 1 / 4 := by
    rw [hA2]; exact (pow_le_pow_left₀ ha0.le h2 2).trans (by norm_num)
  have Alo : 1 / 2 ^ 52 ≤ A2 := by
    rw [hA2]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) h1 2)
  have aA : 1 / 2 ^ 78 ≤ val a * A2 :=
    le_trans (by norm_num) (mul_le_mul h1 Alo (by positivity) ha0.le)
  have aA0 : 0 ≤ val a * A2 := le_trans (by positivity) aA
  have aA4 : val a * A2 ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left A1 ha0.le
    linarith only [this, h2]
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := big1
  have W0' : (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 52 := by positivity
  have tiny : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 200 := by norm_num
  obtain ⟨fsh, vsh, fy, vy, fp, vp, fah, fal, vl, al0, al1, ah0⟩ := split_spec m ha h1 h2
  have hres : shaPoly m a = (ExecFloat.Binary.add a (shaPolyP m a) m,
      ExecFloat.Binary.add (ExecFloat.Binary.sub (shaPolyP m a)
        (ExecFloat.Binary.sub (ExecFloat.Binary.add a (shaPolyP m a) m) a m) m)
        (shaPolyTail m a) m) := rfl
  have htl : shaPolyTail m a = ExecFloat.Binary.add
      (ExecFloat.Binary.add
        (ExecFloat.Binary.mul (ExecFloat.Binary.mul
          (ExecFloat.Binary.mul (hi a 41) (hi a 41) m) (hi a 41) m) (d64 wNfC6l) m)
        (ExecFloat.Binary.mul (ExecFloat.Binary.mul (ExecFloat.Binary.sub a (hi a 41) m)
          (ExecFloat.Binary.add (ExecFloat.Binary.mul (hi a 41) (hi a 41) m)
            (ExecFloat.Binary.mul a (ExecFloat.Binary.add a (hi a 41) m) m) m) m) (d64 wNfC6) m) m)
      (ExecFloat.Binary.mul (ExecFloat.Binary.mul (ExecFloat.Binary.mul a
          (ExecFloat.Binary.mul a a m) m) (ExecFloat.Binary.mul a a m) m)
        (shaPolyQ m (ExecFloat.Binary.mul a a m)) m) m := rfl
  rw [hres]
  dsimp only
  rw [htl]
  generalize shaPolyP m a = p at fp vp ⊢
  generalize hi a 41 = ah at fsh vsh fy vy vp fah fal vl al0 al1 ah0 ⊢
  generalize ExecFloat.Binary.sub a ah m = dl at fal vl ⊢
  obtain ⟨fm2, m2e, m2b⟩ := al_spec m ha h1 h2 fah ah0 fal vl al0 al1 fsh vsh
  rw [← hA2] at m2e m2b
  generalize ExecFloat.Binary.mul (ExecFloat.Binary.mul dl (ExecFloat.Binary.add
    (ExecFloat.Binary.mul ah ah m) (ExecFloat.Binary.mul a (ExecFloat.Binary.add a ah m) m) m) m)
    (d64 wNfC6) m = m2 at fm2 m2e m2b ⊢
  set al := val a - val ah with hal
  clear_value al
  set W0 := val ah * val ah + val a * (val a + val ah) with hW0
  clear_value W0
  have aha : val ah ≤ val a := by linarith only [al0, hal]
  set Y := val ah * val ah * val ah with hY
  clear_value Y
  have Y0 : 0 ≤ Y := hY ▸ mul_nonneg (mul_self_nonneg _) ah0
  have Ya : Y ≤ val a * A2 := by
    have := mul_le_mul (mul_le_mul aha aha ah0 ha0.le) aha ah0 (mul_nonneg ha0.le ha0.le)
    rw [hY, hA2]; refine this.trans (le_of_eq ?_); ring
  obtain ⟨fc1, c1e, c1b⟩ := c1_spec m fy vy Y0 Ya aA aA4
  generalize ExecFloat.Binary.mul (ExecFloat.Binary.mul (ExecFloat.Binary.mul ah ah m) ah m)
    (d64 wNfC6l) m = c1 at fc1 c1e c1b ⊢
  have sm {r x : ℝ} (h : |r - x| ≤ 1001 / 1000 / 2 ^ 52 * |x| + 1 / 2 ^ 400)
      (hx : 1 / 2 ^ 200 ≤ x) : |r - x| ≤ 1002 / 1000 / 2 ^ 52 * x := by
    have x0 : 0 ≤ x := le_trans (by positivity) hx
    rw [abs_of_nonneg x0] at h
    have k : (1 : ℝ) / 2 ^ 400 ≤ 1 / 1000 / 2 ^ 52 * (1 / 2 ^ 200) := by norm_num
    have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 1 / 1000 / 2 ^ 52)
    linarith only [h, k, this]
  have aa0 : 0 ≤ val a * val a := mul_self_nonneg _
  have eaa : val a * val a = A2 := by rw [hA2, sq]
  obtain ⟨fs, es⟩ := mul_op m ha ha (by rw [abs_of_nonneg aa0, eaa]; linarith only [A1])
  rw [eaa] at es
  have es' := sm es (le_trans (by norm_num) Alo)
  obtain ⟨fc3, c3a, c3b⟩ := c3_spec m ha h1 h2 fs (hA2 ▸ es')
  rw [← hA2] at c3a c3b
  generalize ExecFloat.Binary.mul (ExecFloat.Binary.mul (ExecFloat.Binary.mul a
    (ExecFloat.Binary.mul a a m) m) (ExecFloat.Binary.mul a a m) m)
    (shaPolyQ m (ExecFloat.Binary.mul a a m)) m = c3 at fc3 c3a c3b ⊢
  set P := polyR A2 with hP
  clear_value P
  obtain ⟨Z, hZ⟩ : ∃ t, t = val a * A2 ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := hZ ▸ mul_nonneg ha0.le (sq_nonneg _)
  have Z1 : Z ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A0 A1 2) ha0.le
    linarith only [this, h2, hZ]
  have c12 : |val c1 + val m2| ≤ val a * A2 / 3900 := by
    refine (abs_add_le _ _).trans ((add_le_add c1b m2b).trans ?_)
    linarith only [aA0]
  obtain ⟨fc, ec⟩ := add_op m fc1 fm2 (c12.trans (by linarith only [aA4]))
  set c := ExecFloat.Binary.add c1 m2 m with hcd
  clear_value c
  have ec' := ec.trans (add_le_add (mul_le_mul_of_nonneg_left c12 W0') le_rfl)
  have ce : |val c - (val c1 + val m2)| ≤ 1 / 2 ^ 52 * (val a * A2) / 3000 := by
    have t : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 52 / 2 ^ 20 * (1 / 2 ^ 78) := by norm_num
    have t' := mul_le_mul_of_nonneg_left aA (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52 / 2 ^ 20)
    linarith only [ec', t, t', aA0]
  have cb : |val c| ≤ val a * A2 / 3000 := by
    have k := abs_le_of_sub ce
    have k2 := mul_le_mul_of_nonneg_right (show (1 / 2 ^ 52 : ℝ) ≤ 1 / 100 by norm_num) aA0
    linarith only [k, k2, c12, aA0]
  have cc3 : |val c + val c3| ≤ val a * A2 / 3000 + val a * A2 ^ 2 / 119 :=
    (abs_add_le _ _).trans (add_le_add cb c3b)
  have cc3s : val a * A2 / 3000 + val a * A2 ^ 2 / 119 ≤ 1 / 1000 := by
    rw [← hZ]; linarith only [aA4, Z1]
  obtain ⟨ftl, etl⟩ := add_op m fc fc3 (cc3.trans (cc3s.trans (by norm_num)))
  set tl := ExecFloat.Binary.add c c3 m with htl
  clear_value tl
  have etl' := etl.trans (add_le_add (mul_le_mul_of_nonneg_left cc3 W0') le_rfl)
  have tle : |val tl - (val c + val c3)| ≤ 1001 / 1000 * (1 / 2 ^ 52) *
      (val a * A2 / 3000 + val a * A2 ^ 2 / 119) + 1 / 2 ^ 400 := by
    linarith only [etl']
  have tlb : |val tl| ≤ 1001 / 1000 * (val a * A2 / 3000 + val a * A2 ^ 2 / 119) := by
    have k := abs_le_of_sub tle
    have k2 := mul_le_mul_of_nonneg_right
      (show (1001 / 1000 * (1 / 2 ^ 52) : ℝ) ≤ 1 / 2000 by norm_num)
      (show 0 ≤ val a * A2 / 3000 + val a * A2 ^ 2 / 119 by rw [← hZ]; linarith only [aA0, Z0])
    have t : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2000 / 3000 * (1 / 2 ^ 78) := by norm_num
    have t' := mul_le_mul_of_nonneg_left aA (by positivity : (0 : ℝ) ≤ 1 / 2000 / 3000)
    rw [← hZ] at k k2 cc3 ⊢
    linarith only [k, k2, t, t', cc3, Z0]
  -- the sum `a + p`
  have pe0 : 0 ≤ val p := by rw [vp]; exact mul_nonneg Y0 (by positivity)
  have pu : val p ≤ val a / 20 := by
    have k := mul_le_mul Ya (show (87381 / 2 ^ 19 : ℝ) ≤ 1 / 5 by norm_num) (by positivity) aA0
    have := mul_le_mul_of_nonneg_left A1 ha0.le
    rw [vp]; linarith only [k, this]
  have ap0 : 0 ≤ val a + val p := add_nonneg ha0.le pe0
  obtain ⟨fhh, ehh⟩ := add_op m ha fp (by rw [abs_of_nonneg ap0]; linarith only [pu, h2])
  set h := ExecFloat.Binary.add a p m with hhd
  clear_value h
  obtain ⟨-, vhh⟩ := addM_spec m ha fp (show |val a + val p| ≤ 2 ^ (1023 : ℤ) by
    rw [abs_of_nonneg ap0]; linarith only [pu, h2, big])
  have ehh' := sm ehh (le_trans (le_trans (by norm_num) h1) (le_add_of_nonneg_right pe0))
  have hb := abs_le.1 ehh'
  have hlo : val a / 2 ≤ val h := by
    have := mul_le_mul_of_nonneg_right (show (1002 / 1000 / 2 ^ 52 : ℝ) ≤ 1 / 4 by norm_num) ap0
    linarith only [hb.1, this, pe0, ha0]
  have hhi : val h ≤ 2 * val a := by
    have := mul_le_mul_of_nonneg_right (show (1002 / 1000 / 2 ^ 52 : ℝ) ≤ 1 / 4 by norm_num) ap0
    linarith only [hb.2, this, pu, ha0]
  have stb : Model.roundAt fmt (val h - val a) = val h - val a :=
    sterbenz (onGrid_val fhh) (onGrid_val ha) (by linarith only [hhi])
      (by linarith only [hlo, ha0])
  have hsa : OnGrid (val h - val a) := by
    rw [← stb]; exact onGrid_roundAt _
  obtain ⟨fd, vd⟩ := subM_exact m fhh ha
    (show |val h - val a| ≤ 2 ^ (1023 : ℤ) by
      have : |val h - val a| ≤ 8 := by
        rw [abs_le]; constructor <;> linarith only [hlo, hhi, h2, ha0]
      linarith only [this, big]) hsa
  set d := ExecFloat.Binary.sub h a m with hd
  clear_value d
  have pd : |val p - val d| ≤ 1002 / 1000 / 2 ^ 52 * (val a + val p) := by
    have e : val p - val d = -(val h - (val a + val p)) := by rw [vd]; ring
    rw [e, abs_neg]; exact ehh'
  have pd' : |val p - val d| ≤ val a * (22 / 10 / 2 ^ 52 / 2) := by
    refine pd.trans ((mul_le_mul_of_nonneg_left (show val a + val p ≤ val a * (21 / 20) by
      linarith only [pu]) (by positivity)).trans ?_)
    linarith only [ha0]
  obtain ⟨fe, ee⟩ := subM_err m fp fd (pd'.trans (by linarith only [h2, big, ha0]))
  set ev := ExecFloat.Binary.sub p d m with hev
  clear_value ev
  have ee' := err ee
  have eb1 : |val ev - (val p - val d)| ≤ val a / 2 ^ 90 := by
    have k := ee'.trans (add_le_add (mul_le_mul_of_nonneg_left pd' W0') le_rfl)
    have t : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 26 * (1 / 2 ^ 100) := by norm_num
    have t' := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
    have n := mul_le_mul_of_nonneg_left (show (1001 / 1000 / 2 ^ 52 * (22 / 10 / 2 ^ 52 / 2) +
      1 / 2 ^ 100 : ℝ) ≤ 1 / 2 ^ 90 by norm_num) ha0.le
    linarith only [k, t, t', n]
  have eb2 : |val ev| ≤ val a / 2 ^ 50 := by
    have k := abs_le_of_sub eb1
    have n := mul_le_mul_of_nonneg_left (show (22 / 10 / 2 ^ 52 / 2 + 1 / 2 ^ 90 : ℝ) ≤
      1 / 2 ^ 50 by norm_num) ha0.le
    linarith only [k, pd', n]
  have etl1 : |val ev + val tl| ≤ 1 := by
    refine (abs_add_le _ _).trans ?_
    have : val a / 2 ^ 50 ≤ 1 / 2 := by
      have := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ 50)
      exact this.trans (by norm_num)
    linarith only [eb2, this, tlb, cc3s]
  obtain ⟨fl, el⟩ := add_op m fe ftl (etl1.trans (by norm_num))
  set l := ExecFloat.Binary.add ev tl m with hld
  clear_value l
  -- the truncation
  have T : |Real.sinh (val a) - (val a + val a ^ 3 / 6 + val a ^ 5 * P)| ≤ val a / 2 ^ 64 := by
    have k := sinh_taylor15 ha0.le (h2.trans (by norm_num))
    have e : val a ^ 5 * (1 / 120 + val a ^ 2 * (1 / 5040 + val a ^ 2 * (1 / 362880 +
        val a ^ 2 * (1 / 39916800 + val a ^ 2 * (1 / 6227020800 +
        val a ^ 2 * (1 / 1307674368000)))))) = val a ^ 5 * P := by rw [hP, hA2]; rfl
    rw [e] at k
    refine k.trans ?_
    have p16 := pow_le_pow_left₀ ha0.le h2 16
    have := mul_le_mul_of_nonneg_left p16 ha0.le
    have e2 : val a ^ 17 = val a * val a ^ 16 := by ring
    rw [e2, div_le_iff₀ (by positivity)]
    refine this.trans (le_of_eq ?_)
    ring
  have tot := total (a := val a) (A2 := A2) (U := 1 / 2 ^ 52) (y := Y) (al := al) (W0 := W0)
    (c1 := val c1) (m2 := val m2) (c := val c) (c3 := val c3) (tail := val tl) (e := val ev)
    (l := val l) (h := val h) (p := val p) (d := val d) (P := P)
    (T := Real.sinh (val a) - (val a + val a ^ 3 / 6 + val a ^ 5 * P)) (v := Real.sinh (val a))
    (C6h := 87381 / 2 ^ 19) ha0 hA2 A1 rfl
    (by
      have e : al = val a - val ah := hal
      rw [vp, hY, hW0, e]; ring)
    (by ring) c1e m2e ce c3a tle tlb vd eb1 eb2 el h1 T
  exact ⟨fhh, fl, tot.1, tot.2, hlo, hhi⟩

end Mathri.Sinh
