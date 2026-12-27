# `mathri_logistic*`, `mathri_log1pexp*`, `mathri_logit*`

    logistic(x) = 1/(1 + e^-x)      +∞ → 1, -∞ → +0, ±0 → 1/2
    log1pexp(x) = log(1 + e^x)      +∞ → +∞, -∞ → +0 (softplus)
    logit(x)    = log(x/(1 - x))    0 < x < 1; 1/2 → +0, ±0 → -∞, 1 → +∞ (division by zero), every other x → NaN (invalid)

NaN gives NaN. ISO C has none of the three. `Mathri.Special.Logistic.logistic`, `log1pexp` and `logit` (`Mathri/Special/Logistic/Real.lean`) state them, `Mathri/Special/Logistic/Spec.lean` the promises.

| Function | Accuracy | Axiom |
|---|---|---|
| `mathri_logisticf_cr`, `_in` | correctly rounded in every mode; strict enclosure | `Mathri.TMD.logisticf_cell` |
| `mathri_log1pexpf_cr`, `_in` | the same | `Mathri.TMD.log1pexpf_cell` |
| `mathri_logitf_cr`, `_in` | the same | `Mathri.TMD.logitf_cell` |
| `mathri_logistic_p2`, `mathri_log1pexp_p2`, `mathri_logit_p2` | within 2<sup>2</sup> ulp in round-to-nearest, which the guard sets in the other modes | none |

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_fermi_dirac_0` | [-π/2, π/2] | 113 / 42.5 | 113 / 42.7 | 113 / 42.6 | 113 / 42.4 |
| | All (log-uniform) | 86.6 / 32.4 | 86.5 / 32.5 | 86.7 / 32.4 | 86.8 / 32.4 |
| `mathri_log1pexp_p2` | [-π/2, π/2] | 162 / 53.6<br>(162 / 53.7) | 248 / 247<br>(249 / 248) | 249 / 248<br>(248 / 247) | 248 / 247<br>(247 / 248) |
| | All (log-uniform) | 57.2 / 29.9<br>(57.6 / 30.0) | 156 / 160<br>(157 / 160) | 156 / 160<br>(157 / 160) | 156 / 159<br>(157 / 160) |
| `mathri_log1pexp_p2_x2` | [-π/2, π/2] | 163 / 41.1<br>(163 / 41.2) | 249 / 126<br>(252 / 127) | 253 / 128<br>(250 / 128) | 252 / 128<br>(253 / 128) |
| | All (log-uniform) | 104 / 32.8<br>(104 / 32.7) | 197 / 99.9<br>(197 / 99.6) | 197 / 99.5<br>(198 / 100) | 197 / 99.5<br>(197 / 99.6) |
| `mathri_log1pexp_p2_x4` | [-π/2, π/2] | 203 / 37.4<br>(203 / 37.4) | 300 / 72.5<br>(298 / 71.8) | 300 / 72.5<br>(298 / 71.8) | 300 / 72.4<br>(298 / 71.7) |
| | All (log-uniform) | 164 / 31.0<br>(164 / 30.9) | 269 / 64.9<br>(267 / 64.3) | 269 / 65.1<br>(267 / 64.1) | 269 / 65.0<br>(267 / 64.3) |
| `mathri_log1pexp_p2_x8` | [-π/2, π/2] | 280 / 30.6<br>(279 / 30.6) | 388 / 47.5<br>(387 / 47.2) | 388 / 47.6<br>(387 / 47.1) | 388 / 47.6<br>(389 / 47.3) |
| | All (log-uniform) | 267 / 29.1<br>(267 / 29.0) | 372 / 45.4<br>(372 / 45.5) | 372 / 45.6<br>(372 / 45.4) | 371 / 45.3<br>(371 / 45.4) |
| GSL `gsl_sf_fermi_dirac_0` | [-π/2, π/2] | 119 / 45.4 | 120 / 45.4 | 120 / 45.5 | 119 / 45.3 |
| | All (log-uniform) | 94.9 / 35.6 | 94.5 / 35.1 | 94.5 / 35.1 | 93.9 / 35.2 |
| `mathri_log1pexpf_cr` | [-π/2, π/2] | 168 / 54.6<br>(169 / 54.8) | 279 / 281<br>(284 / 285) | 279 / 278<br>(285 / 286) | 280 / 281<br>(285 / 286) |
| | All (log-uniform) | 89.9 / 40.1<br>(90.0 / 39.8) | 202 / 203<br>(202 / 204) | 201 / 203<br>(202 / 203) | 202 / 204<br>(202 / 205) |
| `mathri_log1pexpf_cr_x4` | [-π/2, π/2] | 199 / 39.3<br>(198 / 39.0) | 311 / 77.9<br>(309 / 77.8) | 310 / 77.8<br>(309 / 77.6) | 311 / 77.9<br>(310 / 77.5) |
| | All (log-uniform) | 192 / 38.0<br>(192 / 38.1) | 302 / 76.1<br>(301 / 75.9) | 301 / 76.0<br>(301 / 75.9) | 303 / 76.0<br>(303 / 75.8) |
| `mathri_log1pexpf_cr_x8` | [-π/2, π/2] | 302 / 32.2<br>(301 / 32.4) | 421 / 52.3<br>(422 / 52.3) | 423 / 52.5<br>(423 / 52.5) | 432 / 53.1<br>(432 / 53.5) |
| | All (log-uniform) | 303 / 32.3<br>(303 / 32.4) | 421 / 52.4<br>(422 / 52.4) | 424 / 52.4<br>(423 / 52.4) | 433 / 53.4<br>(432 / 53.6) |
| `mathri_log1pexpf_cr_x16` | [-π/2, π/2] | 557 / 33.9<br>(557 / 33.9) | 710 / 43.8<br>(707 / 43.8) | 711 / 43.7<br>(712 / 43.8) | 727 / 44.6<br>(725 / 44.3) |
| | All (log-uniform) | 560 / 34.0<br>(561 / 34.0) | 711 / 43.6<br>(713 / 43.7) | 715 / 43.9<br>(717 / 43.9) | 728 / 44.5<br>(726 / 44.5) |
| pxfm `f_logistic` | [-π/2, π/2] | 68.8 / 12.2 | 68.8 / 12.3 | 68.2 / 12.1 | 68.2 / 12.1 |
| | All (log-uniform) | 23.8 / 17.2 | 23.6 / 17.0 | 23.4 / 17.0 | 23.6 / 17.0 |
| `mathri_logistic_p2` | [-π/2, π/2] | 79.6 / 12.7<br>(79.6 / 12.6) | 160 / 161<br>(160 / 161) | 160 / 161<br>(160 / 161) | 160 / 161<br>(160 / 161) |
| | All (log-uniform) | 24.8 / 18.8<br>(24.7 / 18.8) | 113 / 115<br>(113 / 118) | 113 / 118<br>(114 / 118) | 113 / 118<br>(113 / 118) |
| `mathri_logistic_p2_x2` | [-π/2, π/2] | 88.4 / 13.4<br>(88.5 / 13.4) | 179 / 91.4<br>(179 / 91.3) | 179 / 91.4<br>(179 / 91.1) | 179 / 91.5<br>(179 / 91.1) |
| | All (log-uniform) | 54.5 / 19.3<br>(54.8 / 19.3) | 141 / 72.0<br>(142 / 72.4) | 141 / 72.0<br>(141 / 71.8) | 141 / 72.2<br>(141 / 72.1) |
| `mathri_logistic_p2_x4` | [-π/2, π/2] | 120 / 14.1<br>(120 / 14.1) | 223 / 53.3<br>(222 / 53.3) | 221 / 53.1<br>(222 / 53.2) | 220 / 53.2<br>(222 / 53.2) |
| | All (log-uniform) | 96.6 / 14.2<br>(96.4 / 14.2) | 185 / 42.9<br>(185 / 43.1) | 185 / 43.0<br>(185 / 43.1) | 186 / 43.1<br>(185 / 43.0) |
| `mathri_logistic_p2_x8` | [-π/2, π/2] | 154 / 14.6<br>(154 / 14.5) | 275 / 32.6<br>(276 / 32.7) | 275 / 32.6<br>(275 / 32.6) | 276 / 32.7<br>(275 / 32.6) |
| | All (log-uniform) | 145 / 14.5<br>(146 / 14.4) | 261 / 31.0<br>(261 / 30.9) | 260 / 30.9<br>(260 / 30.9) | 263 / 31.1<br>(260 / 30.9) |
| pxfm `f_logisticf` | [-π/2, π/2] | 53.1 / 6.6 | 53.1 / 6.6 | 53.1 / 6.6 | 53.2 / 6.6 |
| | All (log-uniform) | 37.0 / 23.0 | 37.0 / 23.1 | 36.9 / 23.1 | 37.0 / 23.0 |
| `mathri_logisticf_cr` | [-π/2, π/2] | 105 / 27.1<br>(105 / 27.5) | 213 / 213<br>(212 / 212) | 214 / 214<br>(213 / 213) | 212 / 216<br>(213 / 214) |
| | All (log-uniform) | 44.7 / 37.0<br>(44.4 / 36.6) | 156 / 158<br>(156 / 158) | 157 / 160<br>(157 / 159) | 158 / 160<br>(157 / 160) |
| `mathri_logisticf_cr_x4` | [-π/2, π/2] | 122 / 17.5<br>(122 / 17.5) | 223 / 57.0<br>(223 / 57.0) | 223 / 57.0<br>(223 / 57.0) | 224 / 56.8<br>(226 / 57.0) |
| | All (log-uniform) | 178 / 40.8<br>(177 / 40.7) | 281 / 71.5<br>(280 / 71.7) | 280 / 71.4<br>(282 / 71.7) | 282 / 71.5<br>(283 / 71.8) |
| `mathri_logisticf_cr_x8` | [-π/2, π/2] | 173 / 16.3<br>(174 / 16.3) | 299 / 36.6<br>(299 / 36.7) | 299 / 36.7<br>(300 / 36.7) | 309 / 37.4<br>(309 / 37.4) |
| | All (log-uniform) | 414 / 49.0<br>(411 / 48.7) | 536 / 66.0<br>(539 / 66.0) | 538 / 66.3<br>(538 / 66.1) | 548 / 66.9<br>(548 / 67.2) |
| `mathri_logisticf_cr_x16` | [-π/2, π/2] | 281 / 16.3<br>(282 / 16.3) | 429 / 26.4<br>(428 / 26.4) | 432 / 26.5<br>(431 / 26.4) | 445 / 27.1<br>(444 / 27.0) |
| | All (log-uniform) | 845 / 51.9<br>(846 / 51.9) | 969 / 60.1<br>(968 / 60.2) | 968 / 60.2<br>(967 / 60.2) | 981 / 60.8<br>(979 / 60.6) |
| pxfm `f_logit` | (0, 1) | 92.9 / 36.1 | 93.3 / 36.2 | 93.5 / 36.2 | 93.5 / 36.2 |
| | All (log-uniform) | 81.3 / 26.0 | 81.2 / 25.9 | 81.3 / 25.9 | 81.3 / 25.9 |
| `mathri_logit_p2` | (0, 1) | 129 / 42.4<br>(129 / 42.5) | 215 / 216<br>(216 / 216) | 215 / 217<br>(213 / 216) | 215 / 217<br>(212 / 216) |
| | All (log-uniform) | 120 / 36.3<br>(120 / 36.3) | 204 / 205<br>(204 / 204) | 204 / 205<br>(204 / 205) | 204 / 205<br>(204 / 205) |
| `mathri_logit_p2_x2` | (0, 1) | 144 / 42.3<br>(144 / 42.2) | 233 / 119<br>(233 / 119) | 234 / 119<br>(233 / 119) | 234 / 120<br>(234 / 120) |
| | All (log-uniform) | 118 / 26.9<br>(118 / 26.9) | 203 / 105<br>(203 / 106) | 203 / 105<br>(204 / 105) | 204 / 105<br>(203 / 105) |
| `mathri_logit_p2_x4` | (0, 1) | 221 / 42.1<br>(222 / 42.1) | 320 / 77.4<br>(319 / 77.4) | 319 / 77.5<br>(319 / 77.2) | 319 / 77.4<br>(319 / 77.5) |
| | All (log-uniform) | 159 / 25.7<br>(159 / 25.7) | 251 / 60.5<br>(252 / 60.5) | 252 / 60.4<br>(251 / 60.5) | 252 / 60.5<br>(251 / 60.4) |
| `mathri_logit_p2_x8` | (0, 1) | 356 / 40.7<br>(356 / 40.7) | 453 / 55.6<br>(452 / 55.5) | 453 / 55.5<br>(454 / 55.5) | 453 / 55.6<br>(453 / 55.5) |
| | All (log-uniform) | 226 / 24.5<br>(226 / 24.5) | 322 / 39.2<br>(323 / 39.1) | 322 / 39.2<br>(323 / 39.2) | 323 / 39.2<br>(322 / 39.2) |
| pxfm `f_logitf` | (0, 1) | 49.9 / 10.4 | 49.9 / 10.4 | 49.9 / 10.4 | 49.9 / 10.4 |
| | All (log-uniform) | 47.4 / 10.3 | 47.5 / 10.3 | 47.5 / 10.3 | 47.5 / 10.3 |
| `mathri_logitf_cr` | (0, 1) | 139 / 43.7<br>(137 / 43.9) | 247 / 252<br>(249 / 253) | 248 / 252<br>(248 / 252) | 248 / 254<br>(249 / 253) |
| | All (log-uniform) | 127 / 37.4<br>(127 / 37.3) | 241 / 242<br>(239 / 240) | 239 / 242<br>(239 / 242) | 239 / 241<br>(239 / 241) |
| `mathri_logitf_cr_x4` | (0, 1) | 221 / 43.6<br>(221 / 43.7) | 321 / 81.3<br>(321 / 81.3) | 321 / 81.2<br>(322 / 81.2) | 323 / 81.3<br>(322 / 81.1) |
| | All (log-uniform) | 145 / 25.6<br>(145 / 25.6) | 247 / 62.2<br>(246 / 62.1) | 246 / 62.2<br>(246 / 62.1) | 247 / 62.0<br>(247 / 62.1) |
| `mathri_logitf_cr_x8` | (0, 1) | 377 / 40.8<br>(376 / 40.7) | 499 / 61.2<br>(499 / 61.2) | 500 / 61.3<br>(500 / 61.3) | 508 / 62.5<br>(509 / 62.5) |
| | All (log-uniform) | 247 / 24.1<br>(239 / 23.9) | 365 / 44.3<br>(365 / 44.3) | 366 / 44.5<br>(365 / 44.5) | 374 / 45.5<br>(376 / 45.6) |
| `mathri_logitf_cr_x16` | (0, 1) | 761 / 46.1<br>(760 / 46.3) | 881 / 54.4<br>(881 / 54.5) | 885 / 54.5<br>(882 / 54.4) | 894 / 55.2<br>(894 / 55.2) |
| | All (log-uniform) | 482 / 28.8<br>(485 / 28.9) | 605 / 37.2<br>(605 / 37.1) | 605 / 37.3<br>(605 / 37.2) | 616 / 37.8<br>(615 / 37.8) |

## Programs

All of them are compositions of the binary64 `e^x` (`E`), `log(1 + x)` (`L`) and `log x` of `mathri_exp_p0`, `mathri_log1p_p0` and `mathri_log_p0` without FMA, each within one ulp. No program has an FMA, so each serves both ladders. The formulas are chosen so that no step cancels:

    logistic x = 1/(1 + E(-x))
    log1pexp x = L(E(x))
    logit x    = -L((1 - 2x)/x)  for x < 1/2,   L((2x - 1)/(1 - x))  from 1/2 on

`log(1 + t)` for `t ≥ 0` passes on a relative error of `t` with a factor of at most about 1 (`Mathri.Special.Logistic.log1p_relK`), and `1 - 2x`, `2x - 1` and `1 - x` are rounded once from exact operands. The three kernels are within 2<sup>-50</sup> relatively (`Mathri/Special/Logistic/F64/Kernel.lean`).

### binary32

`Mathri/Special/Logistic/F32/Fn.lean`. The program finds one binary64 `v` in the cell of the 25-bit grid (binary32's values and their midpoints) that holds the exact value; `_cr` returns `v` rounded, `_in` its ends (`Mathri.Special.Logistic.posEnds`, `Mathri.F32.tail2FM`). In the directed modes `_cr` runs `_in` (`dirs32`).

    logistic   -104 < x < 18, |x| ≥ 2^-15   the kernel, or the value listed for x (17 inputs)
               2^-24 ≤ |x| < 2^-15          (1/2 + x/4) ∓ 2^-52, towards 1/2
               0 < |x| < 2^-24              1/2 ± 2^-40
               x ≤ -104, x ≥ 18             2^-200, 1 - 2^-40
    log1pexp   -104 < x < 24                the kernel, or the value listed for x (29 inputs)
               x ≤ -104                     2^-200
               x ≥ 24                       x; the ends are x and the next binary32
    logit      0 < x < 1, x ≠ 1/2           the kernel with its sign, or the value listed for x (51 inputs)

- Near `0`, `logistic x` lies less than 2<sup>-49</sup> from `1/2 + x/4`, towards `1/2`, and `1/2 + x/4` is often on the grid itself: no search is needed there (`Mathri.Special.Logistic.edge_pos`, `edge_neg`), and a list would have hundreds of inputs.
- From `24` on, `x < log1pexp x < x + 2^-30`, less than half an ulp above `x` (`next_enclX`).
- The axioms (`Mathri/Special/Logistic/F32/CR/TMD.lean`): for every binary32 `x` of the ranges with a kernel, the cell of the exact value holds everything within 2<sup>-50</sup> of it, relatively, but for the listed inputs, whose cell is listed. `tools/tmd_logisticf_cell.c` decided every input with MPFR (341835776 for `logistic`, 1065353214 for `logit`, all of `(-104, 24)` for `log1pexp`), in 2 to 8 minutes per function on 4 cores of a cloud machine.
- `tools/gen_logisticf_cr.py` writes the exceptions and their perfect hashes (`Mathri/Special/Logistic/F32/CR/Data.lean`) and checks every listed cell with mpmath.

### binary64

`Mathri/Special/Logistic/F64/Fn.lean`, the error bounds in `Mathri/Special/Logistic/F64/Ulp.lean` and `UlpLogit.lean`.

    logistic   x < -40            E(x)
               -40 ≤ x < -2       b - b·(b/(1 + b)), b = E(x)
               -2 ≤ x < 40        1/(1 + E(-x))
               x ≥ 40             1
    log1pexp   x < -40            E(x)
               -40 ≤ x < 40       L(E(x))
               x ≥ 40             x
    logit      0 < x < 2^-1000    log x
               2^-1000 ≤ x < 1    as above

- `1/(1 + E(-x))` adds the error of `e^-x`, times `e^-x/(1 + e^-x)`, and two roundings: below 4 ulps only while `e^-x` is not large, hence the second formula, whose correction is below `b/7`.
- `L(E(x))`: the error of `E` counts for 2 ulps at most, and that of `L` for 2, since the ulps of `e^x` and of `log(1 + E(x))` are at most twice that of the result.
- `logit` from `1/4` on: the operands of the quotient are exact. Below, the quotient `t` is at least 2, where `log(1 + t)` passes on at most 5/8 of a relative error.

There is no search of the hardest cases, so no `_cr` and no `_in`. A `_p0` needs the quotients and `1 + e^x` as double-doubles, on the kernels `Mathri.Exp.efnKer64` and `Mathri.Log1p.lnAddD`.

## Tests

`tests/ext_logistic.c` (`tools/check_ext.py`): the public names against MPFR in the four modes, scalar and SPMD, with and without FMA: 11781060 results in each build for the binary32 functions, 18936736 with the binary64 ones.

Once, in round-to-nearest, `_cr` and `_in` on every binary32 `x` with `2^-28 ≤ |x| < 128` for `logisticf` and `log1pexpf` (587202560 inputs each) and with `0 < x < 1` for `logitf` (1065353215), against x87 extended precision, with MPFR where it does not decide: no difference.
