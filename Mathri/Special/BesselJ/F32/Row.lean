/-
A row of the tables of the binary32 Bessel functions `J` and `Y`: a center `c` (the binary64 number next to a zero, if the row has
one), the value `f` there and the 11 coefficients of `h` in `f + z·h(z)`, `z = x - c`, evaluated in binary64 with FMA or without
(`rowV`, `rowIR`). `rowV_err`: the error is relative to `|z|`, but for that of `f`.
-/
module

public import Mathri.Special.BesselI.F32.Row
public import Mathri.Special.BesselK.F32.Small
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR Mathri.F64 Mathri.Poly Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32
  FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `f + z·h(z)` at `z = x - c`. -/
def rowW (fma : Bool) (c f : Binary64) (hs : List Binary64) (x : Binary64) : Binary64 :=
  let z := x - c
  let z2 := z * z
  let z4 := z2 * z2
  maM .nearest fma z (est .nearest fma (pw4 z z2 z4 (z4 * z4)) 4 hs) f

/-- `rowW` from the distance `z` of the centre. -/
def rowZ (fma : Bool) (f : Binary64) (hs : List Binary64) (z : Binary64) : Binary64 :=
  maM .nearest fma z (est .nearest fma (pw4 z (z * z) (z * z * (z * z)) (z * z * (z * z) * (z * z * (z * z)))) 4 hs) f

/-- The row that starts at the entry `r` of the table. -/
def rowV (fma : Bool) (T : List (BitVec 64)) (r : BitVec 32) (x : Binary64) : Binary64 :=
  rowW fma (rwF T r 0) (rwF T r 1) ((List.range 11).map fun k => rwF T r (k + 2)) x

/-- `rowV` from the distance `z` of the centre. -/
def rowZV (fma : Bool) (T : List (BitVec 64)) (r : BitVec 32) (z : Binary64) : Binary64 :=
  rowZ fma (rwF T r 1) ((List.range 11).map fun k => rwF T r (k + 2)) z

/-- `rowZV`, on `[z, r, …]`. -/
def rowZIR (nm : String) (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .let_ "z2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z8" (.mul64 (v# 0) (v# 0)) <|
  maIR fma (v# 3) (estIR fma pw4IR 4 ((List.range 11).map fun k => rwIR nm T (v# 4) (k + 2))) (rwIR nm T (v# 4) 1)

theorem rowZIR_eval (nm : String) (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} (r : BitVec 32) (z : Binary64)
    (ρ : Env Γ) (rd : ℕ → Binary32) :
    (rowZIR nm fma T).evalM .nearest rd (.cons z (.cons r ρ)) = rowZV fma T r z := by
  simp only [rowZIR, Exp.evalM, Env.get, estIR_evalM, maIR_evalM, List.map_map]
  unfold rowZV rowZ
  congr 2
  funext j
  rcases j with _ | _ | _ | j <;> rfl

/-- `rowV`, on `[r, x, …]`. -/
def rowIR (nm : String) (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .let_ "z" (.sub64 (v# 1) (rwIR nm T (v# 0) 0)) (rowZIR nm fma T)

theorem rowIR_eval (nm : String) (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} (r : BitVec 32) (x : Binary64)
    (ρ : Env Γ) (rd : ℕ → Binary32) :
    (rowIR nm fma T).evalM .nearest rd (.cons r (.cons x ρ)) = rowV fma T r x := by
  simp only [rowIR, Exp.evalM, rowZIR_eval]
  rfl

/-- One more square. -/
private theorem sq_step {a : Binary64} {g ε : ℝ} (fa : Fin64 a) (ha : |val a| ≤ 1) (hg : |g| ≤ 1) (he : |val a - g| ≤ ε) :
    Fin64 (a * a) ∧ |val (a * a)| ≤ 1 ∧ |val (a * a) - g ^ 2| ≤ 2 * ε + (1 / 2 ^ 53 + 1 / 2 ^ 200) := by
  have h1 : |val a * val a| ≤ 1 := by rw [abs_mul]; have := mul_le_mul ha ha (abs_nonneg _) zero_le_one; rwa [one_mul] at this
  obtain ⟨f, v⟩ := mul_ok fa fa (h1.trans (by norm_num))
  refine ⟨f, ?_, ?_⟩
  · rw [v, abs_le]
    obtain ⟨b1, b2⟩ := abs_le.1 h1
    exact ⟨rn_ge (by simpa using onGrid_int (-1) (by norm_num)) b1, rn_le onGrid_one b2⟩
  · have r := rn_err (val a * val a)
    rw [← v] at r
    have h2 : |val a * val a - g ^ 2| ≤ 2 * ε := by
      rw [show val a * val a - g ^ 2 = (val a - g) * (val a + g) by ring, abs_mul]
      have h3 : |val a + g| ≤ 2 := (abs_add_le _ _).trans (by linarith only [ha, hg])
      have := mul_le_mul he h3 (abs_nonneg _) ((abs_nonneg _).trans he)
      linarith only [this]
    have t := abs_sub_le (val (a * a)) (val a * val a) (g ^ 2)
    linarith only [r, h1, h2, t]

theorem pw4_ok {z : Binary64} {h : ℝ} (fz : Fin64 z) (hz : |val z| ≤ 1) (hh : |h| ≤ 1) (e : |val z - h| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 200) :
    ∀ j < 4, Fin64 (pw4 z (z * z) (z * z * (z * z)) (z * z * (z * z) * (z * z * (z * z))) j) ∧
      |val (pw4 z (z * z) (z * z * (z * z)) (z * z * (z * z) * (z * z * (z * z))) j)| ≤ 1 ∧
      |val (pw4 z (z * z) (z * z * (z * z)) (z * z * (z * z) * (z * z * (z * z))) j) - h ^ 2 ^ j| ≤ 1 / 2 ^ 49 := by
  have hp : ∀ n, |h ^ n| ≤ 1 := fun n => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hh
  obtain ⟨f1, a1, e1⟩ := sq_step fz hz hh e
  obtain ⟨f2, a2, e2⟩ := sq_step f1 a1 (hp 2) e1
  rw [← pow_mul] at e2
  obtain ⟨f3, a3, e3⟩ := sq_step f2 a2 (hp _) e2
  rw [← pow_mul] at e3
  intro j hj
  rcases j with _ | _ | _ | _ | j
  · exact ⟨fz, hz, by rw [show h ^ 2 ^ 0 = h by ring]; exact e.trans (by norm_num)⟩
  · exact ⟨f1, a1, e1.trans (by norm_num)⟩
  · exact ⟨f2, a2, e2.trans (by norm_num)⟩
  · exact ⟨f3, a3, e3.trans (by norm_num)⟩
  · omega

theorem row_total (fma : Bool) {z H f : Binary64} {h A P : ℝ} (fz : Fin64 z) (fH : Fin64 H) (ff : Fin64 f)
    (ez : |val z - h| ≤ 1 / 2 ^ 53 * |h| + η) (ee : |val H - P| ≤ (4 : ℕ) * (1 / 2 ^ 48 * A) + 4 ^ 4 * (1 / 2 ^ 998))
    (hP : |P| ≤ A) (hA : A ≤ 2 ^ 20) (hz : |h| ≤ 1) (hf : |val f| ≤ 2 ^ 20) (z1 : |val z| ≤ 1) :
    Fin64 (maM .nearest fma z H f) ∧ |val (maM .nearest fma z H f) - (val f + h * P)| ≤
      |h| * ((A + 1) / 2 ^ 44) + |val f| / 2 ^ 51 + 1 / 2 ^ 190 := by
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have h0 := abs_nonneg h
  have A0 : 0 ≤ A := (abs_nonneg _).trans hP
  have n1 : (4 : ℝ) ^ 4 * (1 / 2 ^ 998) = 1 / 2 ^ 990 := by norm_num
  have n2 : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 60 := by norm_num
  rw [n1] at ee
  push_cast at ee
  have η0 : 0 ≤ η := by norm_num [η]
  have H2 : |val H| ≤ 2 * A + 1 := by
    have := abs_le_of_sub ee
    linarith only [this, hP, n2, A0]
  have hB : 2 * A + 1 ≤ 2 ^ 22 := by linarith only [hA]
  have t1 : |(val z - h) * val H| ≤ |h| * ((2 * A + 1) / 2 ^ 53) + 1 / 2 ^ 978 := by
    rw [abs_mul]
    refine (mul_le_mul ez H2 (abs_nonneg _) (by positivity)).trans ?_
    have := mul_le_mul hη hB (by linarith only [A0]) (by positivity)
    have n3 : (1 : ℝ) / 2 ^ 1000 * 2 ^ 22 = 1 / 2 ^ 978 := by norm_num
    rw [n3] at this
    linarith only [this]
  have t2 : |h * (val H - P)| ≤ |h| * (4 * (1 / 2 ^ 48 * A)) + 1 / 2 ^ 990 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ee h0).trans ?_
    have := mul_le_mul_of_nonneg_right hz (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 990)
    linarith only [this]
  have t3 : |h * P| ≤ |h| * A := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hP h0
  have t : |val z * val H - h * P| ≤ |h| * ((2 * A + 1) / 2 ^ 53) + 1 / 2 ^ 978 + (|h| * (4 * (1 / 2 ^ 48 * A)) + 1 / 2 ^ 990) := by
    rw [show val z * val H - h * P = (val z - h) * val H + h * (val H - P) by ring]
    exact (abs_add_le _ _).trans (add_le_add t1 t2)
  have t4 := abs_le_of_sub t
  have s0 := mul_le_mul_of_nonneg_right hz A0
  have hA' := mul_nonneg h0 A0
  have big : |val z * val H| + |val f| ≤ 2 ^ 900 := by
    have : |val z * val H| ≤ 1 * 2 ^ 22 := by
      rw [abs_mul]; exact mul_le_mul z1 (H2.trans hB) (abs_nonneg _) zero_le_one
    have n4 : (1 : ℝ) * 2 ^ 22 + 2 ^ 20 ≤ 2 ^ 900 := by norm_num
    linarith only [this, hf, n4]
  obtain ⟨fv, ev⟩ := ma_ok fma fz fH ff le_rfl big
  refine ⟨fv, ?_⟩
  have tr := abs_sub_le (val (maM .nearest fma z H f)) (val z * val H + val f) (val f + h * P)
  rw [show val z * val H + val f - (val f + h * P) = val z * val H - h * P by ring] at tr
  have n5 : (1 : ℝ) / 2 ^ 978 ≤ 1 / 2 ^ 198 := by norm_num
  have n6 : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 198 := by norm_num
  have n7 : (1 : ℝ) / 2 ^ 190 = 256 * (1 / 2 ^ 198) := by norm_num
  have n8 : (0 : ℝ) ≤ 1 / 2 ^ 198 := by positivity
  generalize (1 : ℝ) / 2 ^ 978 = e1 at *
  generalize (1 : ℝ) / 2 ^ 990 = e2 at *
  rw [n7]
  generalize (1 : ℝ) / 2 ^ 198 = e3 at *
  linarith only [tr, ev, t, t4, t3, n5, n6, n8, h0, hA']

/-- The value of a row from `z`, against the polynomial at `val z`. -/
theorem rowZ_err (fma : Bool) {f z : Binary64} {hs : List Binary64} (ff : Fin64 f) (fz : Fin64 z)
    (fh : ∀ w ∈ hs, Fin64 w) (hl : hs.length = 11) (hA : absF hs ≤ 2 ^ 20) (hf : |val f| ≤ 2 ^ 20) (z1 : |val z| ≤ 1) :
    Fin64 (rowZ fma f hs z) ∧ |val (rowZ fma f hs z) - (val f + val z * pvF hs (val z))| ≤
      |val z| * ((absF hs + 1) / 2 ^ 44) + |val f| / 2 ^ 51 + 1 / 2 ^ 190 := by
  have e0 : |val z - val z| = 0 := by rw [sub_self, abs_zero]
  obtain ⟨fe, ee⟩ := est_spec .nearest fma z1 4 (by norm_num) (pw4_ok fz z1 z1 (by rw [e0]; positivity)) hs fh (by rw [hl]; norm_num)
    (hA.trans (by norm_num))
  have P0 := abs_pvF_le z1 hs
  exact row_total fma fz fe ff (by rw [e0]; exact add_nonneg (by positivity) (by norm_num [η])) ee P0 hA z1 hf z1

/-- **The rounding errors of a row.** -/
theorem rowW_err (fma : Bool) {c f x : Binary64} {hs : List Binary64} (fc : Fin64 c) (ff : Fin64 f) (fx : Fin64 x)
    (fh : ∀ w ∈ hs, Fin64 w) (hl : hs.length = 11) (hA : absF hs ≤ 2 ^ 20) (hf : |val f| ≤ 2 ^ 20) (hz : |val x - val c| ≤ 1) :
    Fin64 (rowW fma c f hs x) ∧ |val (rowW fma c f hs x) - (val f + (val x - val c) * pvF hs (val x - val c))| ≤
      |val x - val c| * ((absF hs + 1) / 2 ^ 44) + |val f| / 2 ^ 51 + 1 / 2 ^ 190 := by
  set h := val x - val c with hh
  obtain ⟨fz, vz⟩ := sub_ok fx fc (by rw [← hh]; exact hz.trans (by norm_num))
  rw [← hh] at vz
  have z1 : |val (x - c)| ≤ 1 := by
    rw [vz, abs_le]
    obtain ⟨b1, b2⟩ := abs_le.1 hz
    exact ⟨rn_ge (by simpa using onGrid_int (-1) (by norm_num)) b1, rn_le onGrid_one b2⟩
  have ez := roundAt_err h
  rw [← vz, u_val] at ez
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have e53 : |val (x - c) - h| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [vz]; have := rn_err h; linarith only [this, hz]
  have A0 := absF_nonneg hs
  obtain ⟨fe, ee⟩ := est_spec .nearest fma hz 4 (by norm_num) (pw4_ok fz z1 hz e53) hs fh (by rw [hl]; norm_num)
    (hA.trans (by norm_num))
  have P0 := abs_pvF_le hz hs
  unfold rowW
  simp only
  set H := est .nearest fma (pw4 (x - c) ((x - c) * (x - c)) ((x - c) * (x - c) * ((x - c) * (x - c)))
    ((x - c) * (x - c) * ((x - c) * (x - c)) * ((x - c) * (x - c) * ((x - c) * (x - c))))) 4 hs
  exact row_total fma fz fe ff ez ee P0 hA hz hf z1

end Mathri.Special.BesselJ.F32
