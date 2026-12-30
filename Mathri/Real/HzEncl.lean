/-
Bounds of the Hurwitz zeta function `ζ(k, c) = Σ 1/(c + m)^k` (`Mathri.Real.hz`) at a rational `c`,
cheap for the kernel: `S` terms on integers, each rounded down (`sumT`; `sumN` at `c = a/2^t`), then the
Euler–Maclaurin formula at `c + S` from the literal list `bernT` of `B_{2i+2}/(2i+2)!`
(`tailL_spec`; `hzNear`, `hzNear_spec` with 13 of them).
-/
module

public import Mathri.Real.LogGamma
public import Mathri.Real.PolyBound
import FloatLib.Numerics.Enclosure.Special.Bernoulli

@[expose] public section

namespace Mathri.Real

open Finset FloatLib.Numerics Mathri.Poly
open scoped Nat

/-- `Σ_{m<S} ⌊2^F/(c + m)^k⌋` for `c = a/T`. -/
def sumT (F T k a : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => Nat.add (sumT F T k a m) (Nat.div (Nat.mul (Nat.pow 2 F) (Nat.pow T k)) (Nat.pow (Nat.add a (Nat.mul m T)) k))

private theorem sumT_succ (F T k a m : ℕ) : sumT F T k a (m + 1) = sumT F T k a m + 2 ^ F * T ^ k / (a + m * T) ^ k := rfl

theorem sumT_spec (F k : ℕ) {T a : ℕ} (hT : 0 < T) (ha : 0 < a) : ∀ S : ℕ,
    (sumT F T k a S : ℝ) ≤ 2 ^ F * ∑ m ∈ range S, 1 / ((a : ℝ) / T + m) ^ k ∧
      2 ^ F * ∑ m ∈ range S, 1 / ((a : ℝ) / T + m) ^ k ≤ sumT F T k a S + S
  | 0 => by simp [sumT]
  | S + 1 => by
    obtain ⟨h1, h2⟩ := sumT_spec F k hT ha S
    have hp : 0 < (a + S * T) ^ k := by positivity
    have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    have e : 2 ^ F * (1 / ((a : ℝ) / T + S) ^ k) = ((2 ^ F * T ^ k : ℕ) : ℝ) / ((a + S * T) ^ k : ℕ) := by
      have : (a : ℝ) / T + S = (a + S * T) / T := by field_simp
      rw [this, div_pow]; push_cast
      field_simp
    have h3 := Nat.cast_div_le (α := ℝ) (m := 2 ^ F * T ^ k) (n := (a + S * T) ^ k)
    have h4 : ((2 ^ F * T ^ k : ℕ) : ℝ) / ((a + S * T) ^ k : ℕ) ≤ ((2 ^ F * T ^ k / (a + S * T) ^ k : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by exact_mod_cast hp)]
      have := Nat.lt_div_mul_add (a := 2 ^ F * T ^ k) hp
      have h5 := (Nat.cast_le (α := ℝ)).2 this.le
      push_cast at h5 ⊢
      linarith only [h5]
    rw [sum_range_succ, mul_add, e, sumT_succ]
    push_cast at h3 h4 ⊢
    constructor <;> linarith only [h1, h2, h3, h4]

/-- `sumT` for `c = a/2^t`. -/
def sumN (F t k a S : ℕ) : ℕ := sumT F (Nat.pow 2 t) k a S

theorem sumN_spec (F t k : ℕ) {a : ℕ} (ha : 0 < a) (S : ℕ) :
    (sumN F t k a S : ℝ) ≤ 2 ^ F * ∑ m ∈ range S, 1 / ((a : ℝ) / 2 ^ t + m) ^ k ∧
      2 ^ F * ∑ m ∈ range S, 1 / ((a : ℝ) / 2 ^ t + m) ^ k ≤ sumN F t k a S + S := by
  have h := sumT_spec F k (T := 2 ^ t) (Nat.two_pow_pos t) ha S
  push_cast at h
  exact h

/-- `B_{2i+2}/(2i+2)!`. -/
def bernT : List ℚ :=
  [1 / 12, -1 / 720, 1 / 30240, -1 / 1209600, 1 / 47900160, -691 / 1307674368000, 1 / 74724249600, -3617 / 10670622842880000,
    43867 / 5109094217170944000, -174611 / 802857662698291200000, 77683 / 14101100039391805440000, -236364091 /
    1693824136731743669452800000, 657931 / 186134520519971831808000000, -3392780147 / 37893265687455865519472640000000,
    1723168255201 / 759790291646040068357842010112000000, -7709321041217 / 134196726836183700385281186201600000000, 151628697551 /
    104199811425742637946218332815360000000, -26315271553053477373 / 713925872841910517552409860896601407488000000000,
    154210205991661 / 165165037094716140555791754978970828800000000, -261082718496449122051 /
    11039333782344056345696120477635448049500160000000000, 1520097643918070802691 /
    2537441048661701096768915546877587895305109504000000000, -2530297234481911294093 /
    166746126054911786359100164509098633120050053120000000000, 25932657025822267968607 /
    67466932568130829732947223083550951296312425840640000000000, -5609403368997817686249127547 /
    576129822649599132654718834688598335537782181720594841600000000000, 19802288209643185928499101 /
    80293206052523318035137285558410989749156973742055751680000000000, -61628132164268458257532691681 /
    9865115270907751302226185584744768422362331819308031672320000000000000, 29149963634884862421418123812691 /
    184213270476714621616730008661056009704456294528302737023565824000000000000, -354198989901889536240773677094747 /
    88366967341461600444717101899062958038679034518088079865439846400000000000000, 2913228046513104891794716413587449 /
    28693059009453069463021866149046084071566112435728434318790612746240000000000000, -1215233140483755572040304994079820246041491
    / 472521648504724881947681632159585722781504396170832356365329971241033924608000000000000000,
    396793078518930920708162576045270521 / 6090962566526697585610281746119502726712054347856432037192871273771827200000000000000,
    -106783830147866529886385444979142647942017 /
    64712335414800923692751028560932355209461413249018048021388966131359499157504000000000000000,
    133872729284212332186510857141084758385627191 /
    3202826649724569998949942171574625330603994155761076432501433921023531974007980032000000000000000,
    -125235502160125163977598011460214000388469 /
    118284684058990330664594137610612317061084222640160620303897173514382580876574720000000000000000,
    43010895638096200108659330496510205957469661721 /
    1603759624156540370182773271995289047972759546742072901957269439532767225855806147657728000000000000000,
    -5827954961669944110438277244641067365282488301844260429 /
    8579000892580528660195091786918216839948295135975948477309820322476390397904697550185671373619200000000000000000,
    923038305114085622008920911661422572613197507651 /
    53641385538152212090695085657500613320921608403394860189828961108445065248806199804202844160000000000000000,
    -1297636253996598563562484002136063152861329885729779 /
    2977096897367447771033577253991284039311149266388414740535507341518701121308744089133257850880000000000000000000,
    31911258890415448330398387349964774884015336567107729499 /
    2890304996099115092675081169590225337456303469595540007921727588889938123779006010953938158101725184000000000000000000,
    -4603784299479457646935574969019046849794257872751288919656867 /
    16461690815211137165829600871670134263406127035317546750260943457842801299152989035302284008923260046540800000000000000000000,
    40902784126466971629833036824055363419700878721225693045893 /
    5773937516664378513936215294651796668990707815752699454910881589517524618975116488031159796112746956718080000000000000000000,
    -2024576195935290360231131160111731009989917391198090877281083932477 /
    11282700832502177780378685129508497245053548244916671489493558736501972031247704637726011265559632129937108054835200000000000000000000,
    15365456265527410548229019707587476657623969457055556552604581 /
    3380524937256660332339375330712733913760679611966890476861222953030720313917551201412483437428091088219301478400000000000000000000,
    -119220589879456137090501038547210167576886388688366240390629080961277 /
    1035499005547894376912697662826636120344488154834783079990029935309535273974651974562358152167585859753005951297257472000000000000000000000,
    235811455804216559976824670249843016755050989933929423246309043145584507 /
    80858011364569595024974541445486371628389105344973387576556433703534643039594203638788457360876445708529214121900300776243200000000000000000000]

private theorem bernT_eq : ∀ i < 45, bernT.getD i 0 =
    (bernoulliTable 92).getD (2 * i + 2) 0 / ((2 * i + 2)! : ℕ) := by decide +kernel

/-- The first 13. -/
def bernL : List ℚ :=
  [1 / 12, -1 / 720, 1 / 30240, -1 / 1209600, 1 / 47900160, -691 / 1307674368000, 1 / 74724249600,
    -3617 / 10670622842880000, 43867 / 5109094217170944000, -174611 / 802857662698291200000,
    77683 / 14101100039391805440000, -236364091 / 1693824136731743669452800000,
    657931 / 186134520519971831808000000]

private theorem bernL_eq : bernL = bernT.take 13 := by decide +kernel

private theorem bern_odd (i : ℕ) : bernoulli (2 * i + 3) = 0 :=
  bernoulli_eq_zero_of_odd ⟨i + 1, by omega⟩ (by omega)

/-- `Σ l_i·p·(k+2n+1)(k+2n+2)…/C²…`: the corrections, `p` the factor of the first. -/
def corr (k C2 : ℚ) : List ℚ → ℕ → ℚ → ℚ
  | [], _, _ => 0
  | b :: l, n, p => b * p + corr k C2 l (n + 1) (p * ((k + (2 * n + 1 : ℕ)) * (k + (2 * n + 2 : ℕ)) / C2))

private theorem corr_eq (k C : ℚ) (hC : C ≠ 0) : ∀ (l : List ℚ) (n : ℕ),
    corr k (C * C) l n ((∏ i ∈ range (2 * n + 1), (k + (i : ℚ))) / C ^ (2 * n + 1)) =
      ∑ i ∈ range l.length, l.getD i 0 * ((∏ j ∈ range (2 * (n + i) + 1), (k + (j : ℚ))) / C ^ (2 * (n + i) + 1))
  | [], n => by simp [corr]
  | b :: l, n => by
    have ih := corr_eq k C hC l (n + 1)
    have e : (∏ i ∈ range (2 * n + 1), (k + (i : ℚ))) / C ^ (2 * n + 1) *
        ((k + (2 * n + 1 : ℕ)) * (k + (2 * n + 2 : ℕ)) / (C * C)) =
        (∏ i ∈ range (2 * (n + 1) + 1), (k + (i : ℚ))) / C ^ (2 * (n + 1) + 1) := by
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, prod_range_succ _ (2 * n + 1 + 1),
        prod_range_succ _ (2 * n + 1)]
      generalize ∏ i ∈ range (2 * n + 1), (k + (i : ℚ)) = P
      field_simp
      ring
    rw [corr, e, ih, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show n + 1 + i = n + (i + 1) by ring]

private theorem sum_even (f : ℕ → ℝ) (hf : ∀ i, f (2 * i + 1) = 0) : ∀ K : ℕ,
    ∑ j ∈ range (2 * (K + 1) - 1), f j = ∑ i ∈ range (K + 1), f (2 * i)
  | 0 => by simp
  | K + 1 => by
    rw [show 2 * (K + 1 + 1) - 1 = (2 * (K + 1) - 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_even f hf K, sum_range_succ (n := K + 1), show 2 * (K + 1) - 1 = 2 * K + 1 by omega, hf,
      show 2 * K + 1 + 1 = 2 * (K + 1) by ring, add_zero]

/-- What the formula gives for `ζ(k, C)`, from the list `l` of its first `B_{2i+2}/(2i+2)!`. -/
def tailL (l : List ℚ) (k : ℕ) (C : ℚ) : ℚ :=
  1 / C ^ k * (C / (k - 1) + 1 / 2 + corr k (C * C) l 0 (k / C))

theorem tailL_spec {N : ℕ} (hN0 : N ≠ 0) (hN : N ≤ 45) {k : ℕ} (hk : 2 ≤ k) {C : ℚ} (hC : (k : ℚ) + 2 * N ≤ C) :
    |hz k C - tailL (bernT.take N) k C| ≤ 4 / 6 ^ (2 * N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hCR : (k : ℝ) + 2 * (M + 1 : ℕ) ≤ C := by exact_mod_cast hC
  have hC0 : (0 : ℝ) < C := by
    have : (0 : ℝ) ≤ (M + 1 : ℕ) := Nat.cast_nonneg _
    linarith only [hCR, hk1, this]
  have hC0' : C ≠ 0 := by rintro rfl; simp at hC0
  have h := abs_zeta_sub_le hk1 (k := M + 1) hN0 (c := C) hCR
  rw [← hz_eq_zeta k hC0, Real.rpow_neg hC0.le, Real.rpow_natCast,
    sum_even _ (fun i => by rw [show 2 * i + 1 + 2 = 2 * i + 3 by ring, bern_odd]; simp) M] at h
  have hc := corr_eq k C hC0' (bernT.take (M + 1)) 0
  have hl : (bernT.take (M + 1)).length = M + 1 := by
    rw [List.length_take, show bernT.length = 45 from rfl]; omega
  simp only [mul_zero, zero_add, range_one, prod_singleton, Nat.cast_zero, add_zero, pow_one, hl] at hc
  have e : ((tailL (bernT.take (M + 1)) k C : ℚ) : ℝ) = ((C : ℝ) ^ k)⁻¹ * ((C : ℝ) / (k - 1) + 1 / 2 +
      ∑ i ∈ range (M + 1), (bernoulli (2 * i + 2) : ℝ) / ((2 * i + 2)! : ℝ) *
        (∏ i ∈ range (2 * i + 1), ((k : ℝ) + (i : ℝ))) / (C : ℝ) ^ (2 * i + 1)) := by
    unfold tailL
    rw [hc]
    push_cast
    rw [one_div]
    congr 2
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < M + 1 := mem_range.1 hi
    have hb := bernT_eq i (by omega)
    rw [getD_bernoulliTable (by omega), ← bernoulli_eq_bernoulli'_of_ne_one (by omega)] at hb
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi', ← List.getD_eq_getElem?_getD, hb]
    push_cast; ring
  rw [e]; exact h

/-- `tailL` of 13 terms. -/
def tailQ (k : ℕ) (C : ℚ) : ℚ := tailL bernL k C

theorem tailQ_spec {k : ℕ} (hk : 2 ≤ k) {C : ℚ} (hC : k + 26 ≤ C) : |hz k C - tailQ k C| ≤ 4 / 6 ^ 26 := by
  rw [tailQ, bernL_eq]
  exact tailL_spec (N := 13) (by norm_num) (by norm_num) hk (by push_cast; linarith only [hC])

/-- `k` of the numerator and the denominator of `q`, evaluated first. -/
def forceQ {α : Type} (q : ℚ) (k : ℤ → ℕ → α) : α := forceZ q.num fun n => forceN q.den fun d => k n d

@[simp] theorem forceQ_eq {α : Type} (q : ℚ) (k : ℤ → ℕ → α) : forceQ q k = k q.num q.den := by
  simp [forceQ]

/-- `|s + 2^F·q - z| + g ≤ e`, on integers, each evaluated once. -/
def nearZ (F s : ℕ) (q : ℚ) (z : ℤ) (g e : ℕ) : Bool :=
  forceN s fun s => forceQ q fun n d =>
    Nat.ble (Nat.add (Int.natAbs (Int.sub (Int.add (Int.mul (Int.ofNat s) (Int.ofNat d))
      (Int.mul (Int.ofNat (Nat.pow 2 F)) n)) (Int.mul z (Int.ofNat d)))) (Nat.mul g d)) (Nat.mul e d)

theorem nearZ_spec {F s : ℕ} {q : ℚ} {z : ℤ} {g e : ℕ} (h : nearZ F s q z g e = true) :
    |(s : ℝ) + 2 ^ F * q - z| + g ≤ e := by
  simp only [nearZ, forceN_eq, forceQ_eq, Nat.ble_eq] at h
  have h' : ((s : ℤ) * q.den + 2 ^ F * q.num - z * q.den).natAbs + g * q.den ≤ e * q.den := h
  have h1 : |(((s : ℤ) * q.den + 2 ^ F * q.num - z * q.den : ℤ) : ℝ)| + g * q.den ≤ e * q.den := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h'
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  have e1 : |(s : ℝ) + 2 ^ F * q - z| * q.den = |(((s : ℤ) * q.den + 2 ^ F * q.num - z * q.den : ℤ) : ℝ)| := by
    have : |(s : ℝ) + 2 ^ F * q - z| * q.den = |((s : ℝ) + 2 ^ F * q - z) * q.den| := by
      rw [abs_mul, abs_of_pos hd]
    rw [this, hq]; congr 1; push_cast; field_simp
  rw [← e1, ← add_mul] at h1
  exact le_of_mul_le_mul_right h1 hd

/-- `ζ(k, c)`, `c = a/2^t`, is within `e·2^-F` of `z·2^-F`, from `S` terms. -/
def hzNear (F t a S k : ℕ) (z : ℤ) (e : ℕ) : Bool :=
  forceN (Nat.pow 2 t) fun T => forceN (Nat.add a (Nat.mul S T)) fun A =>
    forceN (Nat.add S (Nat.succ (Nat.div (Nat.mul (Nat.pow 2 F) 4) (Nat.pow 6 26)))) fun g =>
      Nat.ble 2 k && Nat.ble 1 a && Nat.ble (Nat.mul (Nat.add k 26) T) A &&
        nearZ F (sumN F t k a S) (tailQ k ((A : ℚ) / (T : ℚ))) z g e

/-- The first terms of the series. -/
theorem hz_split {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) (S : ℕ) :
    hz k c = ∑ m ∈ range S, 1 / (c + m) ^ k + hz k (c + S) := by
  unfold hz
  rw [← (summable_hz hk hc).sum_add_tsum_nat_add S]
  congr 1
  refine tsum_congr fun m => ?_
  push_cast
  rw [add_assoc, add_comm (S : ℝ)]

theorem hzNear_spec {F t a S k : ℕ} {z : ℤ} {e : ℕ} (h : hzNear F t a S k z e = true) :
    |hz k ((a : ℝ) / 2 ^ t) - z / 2 ^ F| ≤ e / 2 ^ F := by
  simp only [hzNear, forceN_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨hk, ha⟩, hC⟩, h⟩ := h
  replace hC : (k + 26) * 2 ^ t ≤ a + S * 2 ^ t := hC
  replace h : nearZ F (sumN F t k a S) (tailQ k (((a + S * 2 ^ t : ℕ) : ℚ) / (2 ^ t : ℕ))) z
    (S + (2 ^ F * 4 / 6 ^ 26 + 1)) e = true := h
  have hc : (0 : ℝ) < (a : ℝ) / 2 ^ t := by have : (0 : ℝ) < a := by exact_mod_cast ha
                                            positivity
  have h2 : (0 : ℚ) < (2 ^ t : ℕ) := by positivity
  have ht := tailQ_spec hk (C := ((a + S * 2 ^ t : ℕ) : ℚ) / (2 ^ t : ℕ)) (by
    rw [le_div_iff₀ h2]; exact_mod_cast hC)
  have eC : ((((a + S * 2 ^ t : ℕ) : ℚ) / (2 ^ t : ℕ) : ℚ) : ℝ) = (a : ℝ) / 2 ^ t + S := by
    push_cast; field_simp
  rw [eC] at ht
  obtain ⟨s1, s2⟩ := sumN_spec F t k ha S
  have h' := nearZ_spec h
  have hg : (2 : ℝ) ^ F * (4 / 6 ^ 26) ≤ ((2 ^ F * 4 / 6 ^ 26 + 1 : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := 2 ^ F * 4) (show 0 < 6 ^ 26 by norm_num)
    have h5 := (Nat.cast_le (α := ℝ)).2 this.le
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    push_cast at h5 ⊢
    linarith only [h5]
  have hF : (0 : ℝ) < 2 ^ F := by positivity
  rw [hz_split hk hc S, ← mul_le_mul_iff_of_pos_right hF, div_mul_cancel₀ _ hF.ne']
  rw [show |∑ m ∈ range S, 1 / ((a : ℝ) / 2 ^ t + m) ^ k + hz k ((a : ℝ) / 2 ^ t + S) - z / 2 ^ F| * 2 ^ F =
    |2 ^ F * ∑ m ∈ range S, 1 / ((a : ℝ) / 2 ^ t + m) ^ k + 2 ^ F * hz k ((a : ℝ) / 2 ^ t + S) - z| by
    rw [← abs_of_pos hF, ← abs_mul, abs_of_pos hF]; congr 1; field_simp]
  have t2 := mul_le_mul_of_nonneg_left ht hF.le
  rw [← abs_of_pos hF, ← abs_mul, abs_of_pos hF] at t2
  rw [Nat.cast_add S (_ + 1)] at h'
  obtain ⟨a1, a2⟩ := abs_le.1 t2
  have h3 := abs_le.1 (le_sub_iff_add_le.2 h')
  rw [abs_le]
  constructor <;> linarith only [a1, a2, h3.1, h3.2, s1, s2, hg]

end Mathri.Real
