# `mathri_exp2m1_*`: binary64 `2^x - 1`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `exp2m1` | [-π/2, π/2] | 77.0 / 30.4 | 77.2 / 30.4 | 77.2 / 30.4 | 77.2 / 30.3 |
| | All (log-uniform) | 37.4 / 21.1 | 37.6 / 21.1 | 37.6 / 21.2 | 37.5 / 21.2 |
| Metallic `exp2m1` | [-π/2, π/2] | 119 / 45.0 | 120 / 44.9 | 120 / 44.9 | 120 / 44.9 |
| | All (log-uniform) | 186 / 89.7 | 186 / 89.9 | 186 / 89.9 | 186 / 89.9 |
| pxfm `f_exp2m1` | [-π/2, π/2] | 55.5 / 11.8 | 55.3 / 11.8 | 55.3 / 11.7 | 55.3 / 11.8 |
| | All (log-uniform) | 37.1 / 21.7 | 37.1 / 21.7 | 37.2 / 21.7 | 37.1 / 21.7 |
| `mathri_exp2m1_cr` | [-π/2, π/2] | 49.6 / 14.2<br>(49.5 / 15.9) | 54.5 / 21.7<br>(68.9 / 24.1) | 54.4 / 21.7<br>(68.9 / 24.1) | 54.0 / 21.9<br>(68.9 / 24.1) |
| | All (log-uniform) | 35.8 / 13.6<br>(58.6 / 41.6) | 182 / 178<br>(45.5 / 21.1) | 183 / 178<br>(45.5 / 21.2) | 188 / 185<br>(45.5 / 21.2) |
| `mathri_exp2m1_cr_x2` | [-π/2, π/2] | 63.8 / 13.8<br>(64.6 / 14.7) | 78.9 / 20.5<br>(94.1 / 25.4) | 78.9 / 20.5<br>(94.2 / 25.4) | 79.1 / 20.5<br>(94.2 / 25.4) |
| | All (log-uniform) | 53.8 / 18.4<br>(110 / 44.8) | 263 / 132<br>(70.7 / 22.6) | 265 / 132<br>(70.8 / 22.8) | 267 / 132<br>(70.9 / 22.7) |
| `mathri_exp2m1_cr_x4` | [-π/2, π/2] | 104 / 14.5<br>(105 / 15.3) | 135 / 22.2<br>(158 / 27.4) | 135 / 22.2<br>(158 / 27.4) | 135 / 22.2<br>(159 / 27.5) |
| | All (log-uniform) | 102 / 16.8<br>(230 / 46.7) | 424 / 102<br>(112 / 17.6) | 425 / 103<br>(112 / 17.5) | 437 / 102<br>(112 / 17.6) |
| `mathri_exp2m1_cr_x8` | [-π/2, π/2] | 141 / 14.0<br>(150 / 15.3) | 211 / 22.1<br>(245 / 26.6) | 211 / 22.0<br>(245 / 26.8) | 212 / 22.1<br>(245 / 26.7) |
| | All (log-uniform) | 155 / 17.1<br>(377 / 44.4) | 668 / 82.2<br>(133 / 12.8) | 670 / 82.6<br>(133 / 12.8) | 681 / 82.7<br>(133 / 12.8) |
| `mathri_exp2m1_p0` | [-π/2, π/2] | 41.1 / 6.4<br>(41.6 / 7.1) | 52.6 / 12.3<br>(66.3 / 14.5) | 52.6 / 12.3<br>(66.3 / 14.5) | 52.6 / 12.3<br>(66.3 / 14.5) |
| | All (log-uniform) | 22.7 / 18.2<br>(22.8 / 18.1) | 83.2 / 73.0<br>(48.4 / 24.8) | 83.2 / 73.0<br>(48.5 / 24.8) | 83.2 / 72.9<br>(48.5 / 24.8) |
| `mathri_exp2m1_p0_x2` | [-π/2, π/2] | 48.2 / 5.3<br>(48.4 / 6.0) | 67.0 / 11.0<br>(78.3 / 13.6) | 67.0 / 11.0<br>(78.4 / 13.6) | 66.8 / 11.0<br>(78.3 / 13.6) |
| | All (log-uniform) | 43.1 / 15.0<br>(43.1 / 14.9) | 153 / 69.8<br>(59.3 / 20.3) | 153 / 69.7<br>(59.3 / 20.3) | 153 / 69.8<br>(59.3 / 20.2) |
| `mathri_exp2m1_p0_x4` | [-π/2, π/2] | 73.2 / 5.9<br>(74.2 / 6.4) | 109 / 12.3<br>(121 / 14.8) | 109 / 12.3<br>(121 / 14.9) | 109 / 12.3<br>(121 / 14.9) |
| | All (log-uniform) | 76.4 / 11.4<br>(76.5 / 11.6) | 251 / 56.5<br>(97.4 / 14.1) | 250 / 56.3<br>(97.5 / 14.1) | 250 / 56.5<br>(97.5 / 14.1) |
| `mathri_exp2m1_p0_x8` | [-π/2, π/2] | 84.2 / 5.8<br>(89.0 / 6.4) | 155 / 12.6<br>(175 / 15.8) | 155 / 12.7<br>(175 / 15.8) | 155 / 12.7<br>(176 / 15.8) |
| | All (log-uniform) | 104 / 9.6<br>(109 / 10.0) | 358 / 42.0<br>(141 / 12.2) | 358 / 41.9<br>(141 / 12.2) | 358 / 42.1<br>(141 / 12.2) |
| `mathri_exp2m1_p9` | [-π/2, π/2] | 29.9 / 5.0<br>(36.4 / 5.0) | 52.6 / 12.3<br>(66.4 / 13.7) | 52.6 / 12.3<br>(66.4 / 13.7) | 52.7 / 12.3<br>(66.4 / 13.7) |
| | All (log-uniform) | 22.3 / 18.3<br>(22.6 / 18.6) | 84.0 / 73.3<br>(48.5 / 25.1) | 84.0 / 73.3<br>(48.6 / 25.1) | 84.0 / 73.3<br>(48.6 / 25.2) |
| `mathri_exp2m1_p9_x2` | [-π/2, π/2] | 35.8 / 3.3<br>(36.8 / 3.8) | 66.9 / 11.0<br>(78.3 / 13.6) | 66.9 / 11.0<br>(78.4 / 13.6) | 66.9 / 11.0<br>(78.3 / 13.6) |
| | All (log-uniform) | 46.9 / 16.4<br>(47.9 / 16.4) | 155 / 71.2<br>(59.3 / 20.3) | 155 / 71.3<br>(59.1 / 20.2) | 155 / 71.1<br>(59.2 / 20.3) |
| `mathri_exp2m1_p9_x4` | [-π/2, π/2] | 58.8 / 4.0<br>(60.1 / 4.3) | 109 / 12.3<br>(121 / 14.9) | 109 / 12.4<br>(121 / 14.9) | 109 / 12.3<br>(121 / 14.9) |
| | All (log-uniform) | 84.3 / 13.0<br>(82.5 / 12.8) | 253 / 57.7<br>(97.5 / 14.1) | 254 / 57.6<br>(97.1 / 14.1) | 255 / 57.4<br>(97.4 / 14.1) |
| `mathri_exp2m1_p9_x8` | [-π/2, π/2] | 61.6 / 3.6<br>(67.6 / 3.8) | 155 / 12.7<br>(174 / 15.5) | 155 / 12.7<br>(174 / 15.5) | 155 / 12.6<br>(174 / 15.5) |
| | All (log-uniform) | 109 / 10.5<br>(115 / 10.5) | 368 / 43.2<br>(137 / 12.1) | 368 / 43.4<br>(137 / 12.1) | 367 / 43.5<br>(137 / 12.1) |
| `mathri_exp2m1_p10` | [-π/2, π/2] | 30.2 / 6.1<br>(33.7 / 5.2) | 52.4 / 12.2<br>(66.4 / 13.7) | 52.4 / 12.2<br>(66.4 / 13.7) | 52.5 / 12.2<br>(66.4 / 13.7) |
| | All (log-uniform) | 28.7 / 24.6<br>(29.3 / 24.7) | 83.5 / 72.8<br>(48.6 / 25.6) | 83.5 / 72.8<br>(48.6 / 25.7) | 83.5 / 72.8<br>(48.5 / 25.6) |
| `mathri_exp2m1_p10_x2` | [-π/2, π/2] | 35.2 / 4.3<br>(37.5 / 5.0) | 67.2 / 11.0<br>(80.5 / 13.9) | 67.2 / 11.0<br>(80.5 / 13.9) | 67.1 / 11.0<br>(80.4 / 13.9) |
| | All (log-uniform) | 46.5 / 14.5<br>(60.1 / 24.3) | 159 / 72.6<br>(60.2 / 20.3) | 159 / 72.4<br>(60.2 / 20.3) | 159 / 72.5<br>(60.2 / 20.3) |
| `mathri_exp2m1_p10_x4` | [-π/2, π/2] | 59.8 / 4.4<br>(64.9 / 4.9) | 109 / 12.3<br>(122 / 14.7) | 109 / 12.3<br>(122 / 14.8) | 109 / 12.3<br>(122 / 14.7) |
| | All (log-uniform) | 79.4 / 11.1<br>(127 / 26.1) | 267 / 60.3<br>(96.8 / 13.8) | 268 / 60.3<br>(96.8 / 13.9) | 267 / 60.3<br>(96.9 / 13.8) |
| `mathri_exp2m1_p10_x8` | [-π/2, π/2] | 76.6 / 4.7<br>(78.4 / 4.8) | 159 / 12.7<br>(174 / 15.5) | 159 / 12.7<br>(174 / 15.5) | 159 / 12.7<br>(174 / 15.4) |
| | All (log-uniform) | 118 / 10.4<br>(228 / 25.7) | 384 / 45.3<br>(137 / 12.1) | 384 / 45.2<br>(137 / 12.1) | 384 / 45.3<br>(137 / 12.1) |
| `mathri_exp2m1_in` | [-π/2, π/2] | 57.1 / 15.6<br>(57.4 / 17.2) | 147 / 147<br>(88.1 / 27.4) | 147 / 148<br>(88.2 / 27.4) | 147 / 148<br>(88.1 / 27.4) |
| | All (log-uniform) | 65.2 / 40.9<br>(65.5 / 40.8) | 157 / 155<br>(51.9 / 27.4) | 157 / 155<br>(51.8 / 27.5) | 157 / 155<br>(51.8 / 27.4) |
| `mathri_exp2m1_in_x2` | [-π/2, π/2] | 67.4 / 15.7<br>(68.9 / 17.1) | 175 / 86.1<br>(108 / 28.4) | 175 / 86.1<br>(108 / 28.4) | 175 / 86.1<br>(108 / 28.5) |
| | All (log-uniform) | 113 / 43.7<br>(115 / 44.4) | 215 / 109<br>(68.8 / 25.4) | 215 / 109<br>(68.7 / 25.5) | 216 / 109<br>(68.6 / 25.4) |
| `mathri_exp2m1_in_x4` | [-π/2, π/2] | 109 / 16.3<br>(115 / 18.1) | 207 / 51.4<br>(156 / 27.6) | 207 / 51.4<br>(156 / 27.6) | 207 / 51.3<br>(156 / 27.6) |
| | All (log-uniform) | 217 / 45.2<br>(220 / 45.6) | 301 / 74.3<br>(99.2 / 18.4) | 301 / 74.2<br>(99.3 / 18.4) | 301 / 74.1<br>(99.1 / 18.4) |
| `mathri_exp2m1_in_x8` | [-π/2, π/2] | 162 / 17.1<br>(179 / 19.1) | 268 / 34.0<br>(251 / 29.3) | 268 / 34.0<br>(251 / 29.2) | 267 / 33.9<br>(252 / 29.3) |
| | All (log-uniform) | 377 / 44.3<br>(383 / 44.8) | 470 / 59.0<br>(154 / 17.5) | 471 / 59.0<br>(154 / 17.5) | 470 / 59.0<br>(154 / 17.4) |

The SPMD `cr` computes both the small path and the exp path in every lane and selects (no branch on `x` between `2^-53` and `1024`), which costs more than the branch of the scalar code.

An earlier scratch run in round-to-nearest put CORE-MATH's `cr_exp2m1` (no SPMD version) next to `mathri_exp2m1_cr`: on `|x| ≤ π/2` 76.1 / 30.3 against 71.7 / 28.5 (86.2 / 30.3); on `|x| ≤ 60` 73.0 / 29.6 against 66.6 / 26.3 (80.1 / 27.7).

## Programs

Three programs: `mathri_exp2m1_p9` (within 2^9 ulp, no axiom, which serves `p9` … `p51`; without FMA [`mathri_exp2m1_p10`](#p10) serves the scalar functions from `p10` on), `mathri_exp2m1_p0` (faithful, no axiom) and `mathri_exp2m1_cr` (correctly rounded to nearest under `Mathri.TMD.exp2m1_tmd`). All use FMA; without it each runs its own FMA-free program, proved separately. All are round-to-nearest programs: in another mode the C guard runs them in round-to-nearest, but `mathri_exp2m1_cr` takes the directed modes from the interval version `mathri_exp2m1_in` (strict enclosures under `Mathri.TMD.exp2m1_in_tmd`, with FMA and without; [`_in`](#_in-directed-rounding-modes)).

### The fast paths

The tiny and the huge inputs of `_cr` with FMA take a rounding test on `c·x` or a constant result, chosen by selects, in front of the slow path ([optimizing.md](optimizing.md#inputs-of-every-magnitude), `Mathri/Exp2m1/F64/CR/Trivial.lean`, `QuickInst.lean`).

Each begins with one short kernel in plain binary64 (`Ker.lean`, `Quick.lean`), and ends as `expm1`'s: [expm1.md](expm1.md#the-fast-paths), with the ranges and the widths of the tests. With FMA the kernel is

    s = x + SH;  r = x - (s - SH)          SH = 1.5·2^43: r = x - k/512 exactly, |r| ≤ 2^-10
    t, lam                                 2^(k/512) = t·(1 + lam), t with 42 bits
    P = fma(r², fma(r, C4, C3), fma(r, C2, C1))
    q = fma(r, P, fma(lam, r·C1, lam))     t + t·q within 3.66·2^-63·t of 2^x (ker2_ok)

Without FMA the reduction is the same, and `y = r·RN(log 2)` goes to the polynomial of `e^y - 1` that the three functions share ([expm1.md](expm1.md#the-fast-paths); `NoFma/`): `t + t·q` within `3.17·2^-63·t` of `2^x` (`kerN2_ok`).

The sections below describe the slow paths, whole programs that run where a test fails and outside the range. The slow path of `cr` is the program of [`cr`](#cr).

`mathri_exp2m1_p9` (`P9/`) drops `lam` (`q = r·P`): within 2^9 ulp on `2^-54 ≤ |x| < 900` (`ker92_ok`), 226 ulp at most in 48 million inputs, with `mathri_exp2m1_p0` as its slow path. Without FMA it has the polynomial in `y` and the same range (`ker9N2_ok`), 226 ulp at most in 16 million inputs.

### `p0`

`mathri_exp2m1_p0` (`Mathri/Exp2m1/F64/`) runs the kernel of `mathri_exp2_p0` (`Mathri.Exp2.Ker64`: `(th, fl, sb)` with `th + fl ≈ 2^(x - ie)` and `ie` in the word `sb`; `Mathri.Exp2.F64.Inst`, imported) and subtracts 1 with an exact Fast2Sum, with a polynomial near 0:

    |x| < 2^-60:     y = x·C1                                     C1 = RN(log 2)
    |x| < 2^-7:      y = xh·C1H + (xl·C1H + x·(C1L + x·P2(x)))     xh = hi(x, 28), xh·C1H exact
    -54 ≤ x < 60:    T = th·2^ie (exact),  f = fl·2^ie
                     (big, small) = x > 0 ? (T, -1) : (-1, T)
                     h = big + small,  e = small - (h - big)       h + e = T - 1 exactly
                     y = h + (e + f)
    60 ≤ x < 1024:   y = (th + fl)·2^ie                            the result of exp2's p0
    x < -54, -∞:     -1
    x ≥ 1024, +∞:    +∞ (overflow raised for a finite x)
    NaN:             NaN

`P2` and its coefficients are shared with the binary32 programs (`Mathri.Exp2m1.Poly`; Taylor's coefficients of `2^x - 1` rounded to binary64, `C1H + C1L` a split of `log 2` whose 28-bit `C1H` makes `xh·C1H` exact). With FMA the kernel is `Mathri.Exp2.e64KerIR`; the FMA-free variant is the same shell around `Mathri.Exp2.e64nKerIR`, a program of its own proved separately (`Mathri.Exp2m1.F64.P0.Gen.noFma`). The shell has no FMA of its own. The program computes the main and the large paths and selects one, so that it has no branch on `x` between `2^-7` and `1024`.

Every path is within `2^-54·|2^x - 1|` of `2^x - 1` before its last rounding to nearest, which is then faithful (`faith54`):

- `|x| < 2^-60`: `|2^x - 1 - x·log 2| ≤ (x·log 2)^2`, and `C1` is within `2^-55` of `log 2` (`super_real`).
- `2^-60 ≤ |x| < 2^-7`: `xh·C1H` is exact (`hi_spec` with `k = 28`), `xl = x - xh` exact and at most `2^-24·|x|`; the polynomial and the products are within `2^-56·|2^x - 1|` (`tiny_core`, from the check `Poly7OK` of the coefficients against Taylor's, `poly_tiny`), the two additions add `2^-57·3/2` (`tiny64_real`).
- `-54 ≤ x < 60`, `|x| ≥ 2^-7`: `T = th·2^ie` is exact, `|T| ≥ 1` for `x > 0` and `|T| ≤ 1` for `x < 0`, so `T` and `-1` have opposite signs and the larger first: Fast2Sum gives `h + e = T - 1` exactly (`f2s_opp`: either Sterbenz makes `big + small` exact, or `h` lies within a factor 2 of `big` and `h - big` is exact). With `|2^x - 1| ≥ 2^x/190` from `2^-7` on (`two_rpow_le_abs_sub_one`), the kernel's `44·2^-69` and the roundings of `f` and `e + f` stay within `2^-54·|2^x - 1|` (`main64_real`).
- `60 ≤ x < 1024`: `y = RN(th + fl)·2^ie = RN((th + fl)·2^ie)`, and the `-1` lies below `2^-60·2^x` (`big64_real`).
- `x < -54`: `2^x - 1` lies within `2^-54` of `-1`, below an ulp of it (`m1_spec`).

`Mathri.Exp2m1.p0DFn_spec` proves the program faithful around any kernel that meets `Mathri.Exp2.E64KerGood`, with no axiom. The program rounds to nearest: in the other modes the C guard (`MATHRI_RM_ENTRY`) runs it in round-to-nearest, as `mathri_exp2_p0` does. The modules:

- `Fn`: the model `shellD`, the program `p0DFn` and `p0DFn_run`.
- `ErrReal`: the real bounds of the paths.
- `Tiny`: below `2^-7` (`superD_spec`, `tinyD_spec`).
- `Main`: Fast2Sum on operands of opposite signs (`f2s_opp`), the main and the large paths (`mainD_spec`, `bigD_spec`).
- `Spec`: the word tests of the shell, the ends (`shellD_fin`, `shellD_ends`, `p0DFn_spec`).
- `P0.Gen`: `certified` (FMA) and `noFma`.

### Tests

Against CORE-MATH's `cr_exp2m1` (correctly rounded in every mode), with MPFR deciding any disagreement (none): the 240834 inputs of CORE-MATH's `exp2m1.wc` with both signs and 10^8 random and edge inputs (uniform words, `[-60, 1030]`, `[-1, 1]`, scaled tiny values, integers and their neighbours, `[-2^-6, 2^-6]`, `[1020, 1024]`, `[-56, -50]`), in round-to-nearest, downward, upward and toward zero: both programs (FMA and FMA-free) faithful everywhere, at most 1 ulp from the correctly rounded result; the `x2`, `x4`, `x8` SPMD versions equal to the scalar one on every input.

### `p10`

The scalar tier without FMA from `p10` on, where its latency is about 10% below `p9`'s; the SPMD versions run `p9`, and with FMA it is a work version. `mathri_exp2m1_p10` (`Mathri/Exp2m1/F64/PnFn.lean`, `P10/Gen.lean`) runs `mathri_exp2m1_p0` below `2^-7` in magnitude and `mathri_exp2_p1` ([exp2.md](exp2.md)) less one elsewhere:

    |x| < 2^-7:   the p0 program                    (bits(x) & 0x7fffffffffffffff) < bits(2^-7)
    otherwise:    exp2_p1(x) - 1

From `2^-7` up in magnitude `2^x ≤ 186·|2^x - 1|` (`two_le_186`, from `2^(-1/128) ≤ 185/186`), and `ulp(z) ≤ 2^-52·z + 2^-1074`: an `exp2` within `2^p` ulp of `2^x` gives, after the rounded subtraction, `2^x - 1` within `(372·2^p + 2)` ulp (`m1Fin_real`), 2^10 for `p = 1`. The ends come from the two programs: `±0` from `p0`, `+∞` (from `1024` up), `-1` at `-∞`, and NaN from `exp2_p1`, which the subtraction keeps (`m1DFn_spec`, generic in both programs; `exp2_p0` would give `p9`, but `exp2_p1` is faster). Without FMA it runs the FMA-free programs of both (`Mathri.Exp2m1.F64.P10.Gen.noFma`). It rounds to nearest: in the other modes the C guard (`MATHRI_RM_ENTRY`) runs it in round-to-nearest. On `check_c64.py`'s 19.2 million random and edge inputs it is within 277.3 ulp of `2^x - 1` (just above `2^-7`, where `2^x - 1` is smallest against `2^x`), with FMA and without, its `x2`, `x4`, `x8` versions equal to the scalar one.

### `cr`

`mathri_exp2m1_cr` (`Mathri/Exp2m1/F64/CR/`) reuses the kernel of `mathri_exp2_p0` and the accurate-path data of `exp2` (`Mathri.Exp2.F64.Inst`, `Mathri.Exp2.F64.Data`), and the paths of `mathri_expm1_cr` (`Mathri.Expm1`), on `z = x·log 2` or on `2^x` in place of `e^x`:

    ux = bits(x), ax = ux without its sign
    ax = 0                         x
    ax < 2^-53                     the tiny accurate path (cold)
    ax < 23/256                    the small path, then Ziv's test (cold: the series)
    ax < 54                        as on the two lines below       (tested first: no branch on the sign)
    23/256 ≤ x < 1024              an integer from 1 to 54: RN(2^n - 1) from the word
                                   else the exp path, then Ziv's test (cold: expm1's differences)
    x ≥ 1024, +∞                   +∞                       (overflow raised for a finite x)
    -54 < x ≤ -23/256              an integer from -53 to -1: RN(2^n - 1) from the word
                                   else the exp path, then Ziv's test (cold: expm1's differences)
    x ≤ -54                        -1 + 2^-60, which is -1  (inexact)
    -∞                             -1
    NaN                            NaN

- **Small path**, `2^-53 ≤ |x| < 23/256`: `zh = RN(x·C1)`, `lo = x·C1 - zh` exactly (an FMA, or Dekker's product without FMA), `zl = RN(x·C1L) + lo`; `expm1`'s polynomial path on `zh` (`Mathri.Expm1.emPolyP`) gives `(s, l₀, w₀)` with `s + l₀ ≈ e^zh - 1`, and `l = l₀ + (zl + zl·RN(s + l₀))`, since `e^(zh + zl) - 1 ≈ (e^zh - 1) + zl·(1 + (e^zh - 1))`. The width for Ziv's test is `w = w₀·(2 + 2^-46) + |zh|·2^-100` (`smCRF_spec`, `sm_core`); Ziv's test of `expm1` widened to `w ≤ 4` (`Ziv`).
- **Exp path**, `23/256 ≤ |x|`: `expm1`'s (`Mathri.Expm1.emExpP`) on `exp2`'s kernel at `x` itself: `th + fl ≈ 2^(x - ie)`, `Y = T - 2^-ie` or `2^-ie - T` with an exact Fast2Sum, `2^x - 1 = ±Y·2^ie` (`ExpPath`, `ExpRes`). From `23/256` on, `2^x ≥ 17/16` and `2^-x ≥ 17/16`, which is what `expm1`'s proof needs of `e^x` from `1/16`.
- **Integers**: `2^n - 1` is a binary64 for `-53 ≤ n ≤ 53`, and a tie at `54` (rounded to even, `2^54`). For these words the result is one rounded subtraction of `1` from the exact `2^n` built from the word (`Int`), with no inexact flag where it is exact, and the TMD axiom excludes `54`. (With FMA the first stage takes the integers below 11 in magnitude, and may raise inexact there.)
- **Accurate paths** (straight-line word programs, `Lin…`), each within `2^-118·|2^x - 1|` before its one rounding:
  - `2^-53 ≤ |x| < 23/256`: `A = ⌊|x|·⌊log 2·2^192⌋/2^192⌋ ≈ |x|·log 2·2^190`, `tanh`'s series (`Mathri.Sinh.gThHor`) for `cosh` and `sinh` of `A/2^190`, `V = Y1 ± (X1 - 2^197)` and `atan`'s output (`LinSer`, `AccS`);
  - `|x| ≥ 23/256`: `expm1`'s differences of `2^X` (`Mathri.Expm1.gEmP`, `gEmN` copied with the reduction as a parameter) on `exp2`'s exact `Y = (x + 2048)·2^128` (`LinExp`);
  - `0 < |x| < 2^-53` (`LinTiny`, `AccTiny`): with `y = |x|·log 2`, below `2^-1021` the result is on the grid of `2^-1074` and is `m·⌊log 2·2^128⌋` rounded half up (`m` the low 53 bits of the word; a two-sided copy of `Mathri.Sinh.rn_of_halfUp123`, `rn_halfUp_sub`); up to `2^-128` it is `atan`'s output of `V0 ≈ M·log 2·2^138` with `1023 - e` taken off the exponent field; up to `2^-53`, `V = V0 ± T1 + T2` with `T1 ≈ y²/2` and `T2 ≈ y³/6` in the same scale (`tT_real`, `t2_chain`, `t2_final`).

`Mathri.Exp2m1.crFn64_spec` (with FMA) and `crnFn_spec` (FMA-free, around `Mathri.Exp2.e64nKerIR`, `emHorNIR`, `dkLoIR`) prove the program correctly rounded to nearest around any kernel of `exp2` that keeps `E64KerGood` and any tiny path that keeps `TinyGood` (proved: `accT_good`); `Mathri.Exp2m1.F64.CR.Gen` holds `certified` and `noFma`. `#print axioms` of both: `propext`, `Classical.choice`, `Quot.sound`, `Mathri.TMD.exp2m1_tmd`.

The axiom `Mathri.TMD.exp2m1_tmd` ([`Mathri/Exp2m1/F64/CR/TMD.lean`](../Mathri/Exp2m1/F64/CR/TMD.lean)): for every finite binary64 `x` with `-54 < x < 1024` and `x ≠ 54`, `2^x - 1 ± 2^-118·|2^x - 1|` round to the same binary64 in round-to-nearest. It rests on CORE-MATH's list of worst cases (`exp2m1.wc`: BaCSeL's searches, the subnormal binade scaled up to `2^-106`, and `-54 ≤ x ≤ 1024` with at least 43 identical bits after the round bit). [`tools/tmd_exp2m1.c`](../tools/tmd_exp2m1.c) recomputes with MPFR every listed input with both signs, the inputs of `[2^-1022, 2^-1021)` scaled into every binade up to `2^-106`, and the `2^18` words on each side of the thresholds of the program and of every integer from `-54` to `54`: of 65693498 inputs (147 s on 2 threads) the closest is `0x1.3a6de04d8d384p-22`, at `2^-112.69·|2^x - 1|`, five bits from the bound. It is not proved in `MathriTMD`.

    cc -O2 -o tmd_exp2m1 tools/tmd_exp2m1.c -lmpfr -lgmp -lpthread
    ./tmd_exp2m1 core-math/src/binary64/exp2m1/exp2m1.wc

#### Tests of `cr`

Against CORE-MATH's `cr_exp2m1`, MPFR deciding any disagreement (none): the 481668 inputs of `exp2m1.wc` with both signs and 120482569 inputs in all (random and edge: uniform words, `[-60, 1030]`, `[-1, 1]`, `[-1/8, 1/8]`, log-uniform `|x|` in `[2^-1075, 2^-40)`, `[2^-60, 2^-50)` and `[2^-10, 2^-2)`, subnormals, the integers from `-60` to `1039` and their neighbours up to 3 ulps away, `[-56, -50]`, `[1020, 1024]`, and around `±23/256`), round-to-nearest: both programs (FMA and FMA-free) correctly rounded on every input, the `x2`, `x4`, `x8` SPMD versions equal to the scalar one on every input, and the same exception flags as CORE-MATH except at `±0x1.71547652b82fep-1022`: there the result is `±0x1p-1022` after rounding, `|2^x - 1|` just below `2^-1022`, and CORE-MATH raises underflow (it decides tininess before rounding on this machine), `mathri_exp2m1_cr` only inexact. The accurate paths alone, called on 17.3 million inputs across their domains, give `RN(2^x - 1)` on every one.

### Another program in the directed modes

With FMA and `|x| < 1021`, `exp2m1` first runs the program of [`expm1`](expm1.md#directed-rounding-modes) in the caller's mode, on `x·ln 2` as a double-double and with the kernel of `exp2_cr` ([`Mathri/Exp2m1/F64/AnyMode/`](../Mathri/Exp2m1/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)); `cr` from 2<sup>-56</sup> on.

Without FMA, outside round-to-nearest, the `pN` run that program on every finite `x` with `exp2`'s FMA-free kernel of the mode, faithful with no axiom; `cr` first tries its rounding test on it from 2<sup>-1021</sup> on, and `_in` a two-ended test, going behind the mode switch where it does not decide ([`Mathri/Exp2m1/F64/AnyMode/NoFma/`](../Mathri/Exp2m1/F64/AnyMode/NoFma/)).


### `_in`: directed rounding modes

`mathri_exp2m1_in` ([`Mathri/Exp2m1/F64/IN/`](../Mathri/Exp2m1/F64/IN)) promises a strict enclosure of `2^x - 1` (`Exp2m1Spec64In`, `Mathri.F64.EnclX`: `lo = hi` exactly where `2^x - 1` is a binary64, else no binary64 strictly between them; theorems `Mathri.Exp2m1.F64.IN.Gen.certified` and `.inNoFma`, each proved on its own; `#print axioms` gives Lean's three and `Mathri.TMD.exp2m1_in_tmd`). Wired as entry `exp2m1` of `Mathri.Registry.dirs64` (and of `inFams`), `mathri_exp2m1_cr` takes in round-down, round-up and round-toward-zero the end of it that the mode selects, as `mathri_expm1_cr` does ([expm1.md](expm1.md#directed-rounding-modes)). It keeps `cr`'s shell, fast paths and kernels, and replaces Ziv's test and the rounding by `expm1_in`'s step toward zero (`IN/Fn.lean`). Each case gives a pair `(z, e)` and the ends `endsSF(z, e)` (`Mathri.F64.EndsS`):

    ax = 0                         (x, 0): [x, x]
    ax < 2^-53                     (the tiny accurate path, ux): the truncation, with the sign of x
    ax < 23/256                    the small path, then the step                       (z, bits z)
    23/256 ≤ x < 1024              an integer n from 1 to 53: (2^n - 1, 0), exact
                                   from 54 to 1023: (2^n - 2^(n-53), bits)            ([2^n - 2^(n-53), 2^n])
                                   else the exp path, then the step                    (z, bits z)
    x ≥ 1024                       the largest finite binary64                         ([MAX, +∞])
    -54 < x ≤ -23/256              an integer n from -53 to -1: (2^n - 1, 0), exact
                                   else the exp path, then the step
    x ≤ -54                        -1 + 2^-53                                          ([-1, -1 + 2^-53])
    +∞, -∞, NaN                    [+∞, +∞], [-1, -1], [NaN, NaN]

The tiny inputs first take a rounding test on `c·x` for both ends, in front of the accurate path ([optimizing.md](optimizing.md#inputs-of-every-magnitude), `Mathri/Exp2m1/F64/IN/Tiny.lean`).

- **The step** on `(s, l, w)`: `y = s + l`, `d = (s - y) + l`; if `|d| > w` (on the magnitude words), `y` or the binary64 next to it toward zero (`stepZ`), else the accurate path of the range, which returns the strict truncation itself. On the small path `Mathri.Expm1.emStep_trunc` needs the error of `s + l` below `2^-56·|2^x - 1|` and `|l| ≤ |2^x - 1|/8`: `smP_spec` (`CR/Small.lean`, the bounds of `smCRF_spec` made explicit: error at most `|x|/2^58`, `|l| ≤ |x|/16`) with `|2^x - 1| ≥ |x|/2` below `23/256` (`IN/Step.lean`). On the exp path the step truncates `|T - 2^-ie|` and the scaling by the word keeps that (`e2ExpStep_trunc`, a copy of `expm1_in`'s for `2^x`).
- **The integers**: `intOKIn` is `cr`'s test with the range `1 ≤ x ≤ 1023` above zero and a filter on the low 43 bits of the word; it holds exactly at the integers of the two ranges (`intOKIn_nat`, `intOKIn_of_int`), so the exp path sees none and the axiom can leave them out. Up to `|n| = 53` the subtraction `2^n - 1` is exact (`intV_exact`); from `54` the binary64 below `2^n`, `2^n - 2^(n-53) < 2^n - 1`, is a strict truncation (`intBelow_trunc`; `IN/Int.lean`).
- **Accurate paths**: `cr`'s with `atan`'s truncating output (`Mathri.Atan.arcOutZ`) in place of the rounding one (`exp2m1_accurate_in`, `exp2m1_accurate_neg_in`, `exp2m1_accurate_small_in`, `exp2m1_accurate_tiny_in`; `IN/Lin*.lean`). Each value lies within `2^-118·|2^x - 1|` of `|2^x - 1|` (`cr`'s bounds, stated on their own in `CR/AccTiny.lean`: `accT0_val`, `accT1_val`, `accT2_val`), and the axiom puts every binary64 farther (`IN/AccPath.lean`, `IN/AccTiny.lean`). On the tiny path up to `2^-1021` the output, scaled by `1023 - e` on the word, truncates strictly (`tOutZ_trunc`, `IN/Out.lean`); below `2^-1021` the result is `±⌊|x|·⌊log 2·2^128⌋/2^128⌋·2^-1074`, which truncates strictly on the grid of `2^-1074` (`truncOK_sub`) except at `x = ±2^-1074`, where `0 < |2^x - 1| < 2^-1074` and the ends are `[+0, 2^-1074]` and `[-2^-1074, -0]`. The tiny path's sign word is that of `x`, which is that of the truncation (`endsSF_congr`).

The axiom `Mathri.TMD.exp2m1_in_tmd` ([`Mathri/Exp2m1/F64/IN/TMD.lean`](../Mathri/Exp2m1/F64/IN/TMD.lean)): for every finite `x` with `-54 < x < 1024` that is no integer, no binary64 lies within 2<sup>-118</sup>·|2<sup>x</sup> - 1| of `2^x - 1`. No input is listed. [`tools/tmd_exp2m1.c`](../tools/tmd_exp2m1.c) `in` recomputes with MPFR the inputs of the `cr` audit (`exp2m1.wc` of both signs, the subnormal binade scaled up to `2^-106`, the `2^18` words on each side of the thresholds and of the integers from `-54` to `54`) and those around `±23/256`, the integers left out: of 66740826 inputs (117 s on 2 threads) the closest is `-0x1.0317abf72cb8p-31`, at 2<sup>-111.27</sup>·|2<sup>x</sup> - 1|, seven bits from the bound.

    ./tmd_exp2m1 in core-math/src/binary64/exp2m1/exp2m1.wc

#### Tests of `_in`

Against CORE-MATH's `cr_exp2m1` in the same mode, MPFR deciding any disagreement (none), with FMA and without: `lo` is CORE-MATH's round-down result, `hi` its round-up result, and the end toward zero (`lo` for `x ≥ 0`, `hi` for `x < 0`) its round-toward-zero result, on `exp2m1.wc` of both signs, the edges (64 words on each side of each threshold and of the closest input of the audit, the integers, half-integers and their neighbours from `-60` to `1030`, the powers of two from `2^-1074` to `2^10` of both signs) and `2·10^8` random inputs (value-uniform on `[-60, 1030]`, uniform on `|x| < 0.09`, random words, log-uniform from `2^-60`): 0 differences in 200493419 inputs; the `x2`, `x4`, `x8` SPMD versions equal to the scalar one on every input.
