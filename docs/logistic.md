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
| `mathri_log1pexp_p2` | [-π/2, π/2] | 162 / 53.7<br>(162 / 53.2) | 249 / 248<br>(249 / 248) | 248 / 247<br>(248 / 247) | 249 / 248<br>(249 / 248) |
| | All (log-uniform) | 57.5 / 30.0<br>(57.3 / 30.1) | 157 / 160<br>(157 / 160) | 157 / 160<br>(157 / 160) | 157 / 160<br>(157 / 160) |
| `mathri_log1pexp_p2_x2` | [-π/2, π/2] | 163 / 41.3<br>(163 / 41.3) | 252 / 128<br>(253 / 128) | 254 / 128<br>(250 / 127) | 253 / 128<br>(250 / 127) |
| | All (log-uniform) | 104 / 32.7<br>(104 / 32.7) | 196 / 99.4<br>(198 / 100) | 197 / 99.4<br>(197 / 99.8) | 197 / 99.4<br>(197 / 100) |
| `mathri_log1pexp_p2_x4` | [-π/2, π/2] | 204 / 38.0<br>(203 / 37.5) | 298 / 71.8<br>(298 / 71.8) | 298 / 71.8<br>(298 / 71.8) | 298 / 71.7<br>(298 / 71.7) |
| | All (log-uniform) | 164 / 30.9<br>(164 / 31.0) | 267 / 64.1<br>(267 / 64.2) | 267 / 64.2<br>(267 / 64.2) | 267 / 64.1<br>(267 / 64.1) |
| `mathri_log1pexp_p2_x8` | [-π/2, π/2] | 279 / 30.6<br>(279 / 30.6) | 389 / 47.3<br>(390 / 47.5) | 389 / 47.4<br>(390 / 47.5) | 390 / 47.5<br>(389 / 47.5) |
| | All (log-uniform) | 267 / 29.0<br>(267 / 29.1) | 371 / 45.4<br>(372 / 45.4) | 372 / 45.2<br>(374 / 45.6) | 371 / 45.5<br>(371 / 45.2) |
| GSL `gsl_sf_fermi_dirac_0` | [-π/2, π/2] | 119 / 45.4 | 120 / 45.4 | 120 / 45.5 | 119 / 45.3 |
| | All (log-uniform) | 94.9 / 35.6 | 94.5 / 35.1 | 94.5 / 35.1 | 93.9 / 35.2 |
| `mathri_log1pexpf_cr` | [-π/2, π/2] | 168 / 54.5<br>(169 / 54.8) | 286 / 288<br>(283 / 283) | 287 / 288<br>(284 / 282) | 289 / 286<br>(284 / 284) |
| | All (log-uniform) | 89.7 / 39.8<br>(90.1 / 39.8) | 201 / 203<br>(202 / 203) | 200 / 201<br>(201 / 203) | 202 / 204<br>(201 / 206) |
| `mathri_log1pexpf_cr_x4` | [-π/2, π/2] | 198 / 39.1<br>(198 / 39.0) | 310 / 77.9<br>(311 / 77.9) | 310 / 77.8<br>(311 / 78.0) | 312 / 77.8<br>(311 / 77.9) |
| | All (log-uniform) | 193 / 38.0<br>(192 / 38.0) | 302 / 76.0<br>(301 / 76.0) | 302 / 76.1<br>(301 / 76.0) | 303 / 76.0<br>(303 / 76.0) |
| `mathri_log1pexpf_cr_x8` | [-π/2, π/2] | 302 / 32.3<br>(302 / 32.2) | 422 / 52.3<br>(422 / 52.3) | 423 / 52.5<br>(423 / 52.4) | 432 / 53.3<br>(432 / 53.2) |
| | All (log-uniform) | 303 / 32.3<br>(303 / 32.3) | 423 / 52.2<br>(423 / 52.4) | 423 / 52.5<br>(424 / 52.5) | 434 / 53.1<br>(432 / 53.4) |
| `mathri_log1pexpf_cr_x16` | [-π/2, π/2] | 558 / 33.8<br>(555 / 33.8) | 709 / 43.7<br>(710 / 43.8) | 711 / 43.7<br>(713 / 43.9) | 722 / 44.5<br>(725 / 44.4) |
| | All (log-uniform) | 561 / 33.9<br>(560 / 33.8) | 712 / 43.8<br>(711 / 43.8) | 713 / 43.9<br>(713 / 43.8) | 720 / 44.2<br>(726 / 44.5) |
| pxfm `f_logistic` | [-π/2, π/2] | 68.8 / 12.2 | 68.8 / 12.3 | 68.2 / 12.1 | 68.2 / 12.1 |
| | All (log-uniform) | 23.8 / 17.2 | 23.6 / 17.0 | 23.4 / 17.0 | 23.6 / 17.0 |
| `mathri_logistic_p2` | [-π/2, π/2] | 79.6 / 12.7<br>(79.6 / 12.7) | 130 / 57.4<br>(130 / 57.6) | 130 / 57.4<br>(130 / 57.7) | 130 / 57.3<br>(130 / 57.6) |
| | All (log-uniform) | 24.9 / 18.9<br>(24.9 / 18.8) | 85.1 / 44.4<br>(85.2 / 44.4) | 77.4 / 25.6<br>(77.4 / 25.7) | 85.2 / 44.4<br>(85.3 / 44.4) |
| `mathri_logistic_p2_x2` | [-π/2, π/2] | 88.5 / 13.4<br>(88.3 / 13.4) | 114 / 16.8<br>(114 / 16.8) | 114 / 16.6<br>(114 / 16.7) | 114 / 16.8<br>(114 / 16.8) |
| | All (log-uniform) | 54.9 / 19.3<br>(54.9 / 19.3) | 123 / 28.8<br>(123 / 28.8) | 122 / 28.7<br>(122 / 28.7) | 123 / 28.8<br>(122 / 28.8) |
| `mathri_logistic_p2_x4` | [-π/2, π/2] | 120 / 14.1<br>(120 / 14.2) | 158 / 17.9<br>(157 / 17.9) | 158 / 17.9<br>(158 / 17.9) | 158 / 17.9<br>(158 / 17.9) |
| | All (log-uniform) | 96.5 / 14.1<br>(96.5 / 14.0) | 203 / 28.8<br>(203 / 28.6) | 203 / 28.7<br>(202 / 28.6) | 203 / 28.6<br>(202 / 28.6) |
| `mathri_logistic_p2_x8` | [-π/2, π/2] | 155 / 14.7<br>(155 / 14.6) | 175 / 15.5<br>(175 / 15.4) | 175 / 15.4<br>(175 / 15.5) | 175 / 15.5<br>(175 / 15.5) |
| | All (log-uniform) | 147 / 14.5<br>(147 / 14.5) | 262 / 25.0<br>(262 / 24.9) | 263 / 25.0<br>(261 / 24.9) | 263 / 25.1<br>(261 / 25.0) |
| pxfm `f_logisticf` | [-π/2, π/2] | 53.1 / 6.6 | 53.1 / 6.6 | 53.1 / 6.6 | 53.2 / 6.6 |
| | All (log-uniform) | 37.0 / 23.0 | 37.0 / 23.1 | 36.9 / 23.1 | 37.0 / 23.0 |
| `mathri_logisticf_cr` | [-π/2, π/2] | 105 / 27.1<br>(105 / 27.1) | 210 / 212<br>(211 / 212) | 211 / 213<br>(212 / 213) | 213 / 215<br>(213 / 215) |
| | All (log-uniform) | 44.5 / 36.6<br>(44.4 / 36.6) | 156 / 157<br>(156 / 157) | 157 / 160<br>(157 / 159) | 157 / 160<br>(157 / 160) |
| `mathri_logisticf_cr_x4` | [-π/2, π/2] | 122 / 17.6<br>(122 / 17.6) | 223 / 56.9<br>(223 / 56.9) | 223 / 56.7<br>(223 / 56.9) | 225 / 56.9<br>(225 / 56.9) |
| | All (log-uniform) | 177 / 40.9<br>(178 / 40.8) | 281 / 71.6<br>(280 / 71.6) | 282 / 71.4<br>(280 / 71.5) | 283 / 71.7<br>(283 / 71.6) |
| `mathri_logisticf_cr_x8` | [-π/2, π/2] | 174 / 16.3<br>(174 / 16.3) | 299 / 36.6<br>(299 / 36.6) | 300 / 36.7<br>(300 / 36.7) | 309 / 37.3<br>(309 / 37.3) |
| | All (log-uniform) | 411 / 48.6<br>(413 / 48.7) | 536 / 66.2<br>(537 / 66.1) | 537 / 66.5<br>(538 / 66.1) | 546 / 67.1<br>(547 / 67.0) |
| `mathri_logisticf_cr_x16` | [-π/2, π/2] | 281 / 16.2<br>(280 / 16.2) | 429 / 26.3<br>(429 / 26.2) | 431 / 26.6<br>(430 / 26.3) | 443 / 27.1<br>(442 / 26.8) |
| | All (log-uniform) | 843 / 51.8<br>(847 / 52.0) | 968 / 60.3<br>(971 / 60.4) | 965 / 60.3<br>(970 / 60.3) | 976 / 60.8<br>(981 / 60.9) |
| pxfm `f_logit` | (0, 1) | 92.9 / 36.1 | 93.3 / 36.2 | 93.5 / 36.2 | 93.5 / 36.2 |
| | All (log-uniform) | 81.3 / 26.0 | 81.2 / 25.9 | 81.3 / 25.9 | 81.3 / 25.9 |
| `mathri_logit_p2` | (0, 1) | 129 / 42.6<br>(129 / 42.6) | 67.5 / 15.7<br>(67.5 / 15.7) | 67.6 / 15.7<br>(67.6 / 15.7) | 67.5 / 15.7<br>(67.5 / 15.7) |
| | All (log-uniform) | 120 / 36.5<br>(120 / 36.5) | 79.6 / 24.4<br>(79.6 / 24.5) | 78.8 / 23.9<br>(79.6 / 24.4) | 79.6 / 24.5<br>(79.6 / 24.4) |
| `mathri_logit_p2_x2` | (0, 1) | 144 / 42.4<br>(144 / 42.1) | 79.7 / 13.4<br>(79.6 / 13.4) | 79.5 / 13.3<br>(79.6 / 13.4) | 79.8 / 13.4<br>(79.5 / 13.4) |
| | All (log-uniform) | 118 / 26.9<br>(118 / 26.8) | 117 / 26.4<br>(117 / 26.4) | 117 / 26.4<br>(117 / 26.5) | 117 / 26.4<br>(117 / 26.4) |
| `mathri_logit_p2_x4` | (0, 1) | 222 / 42.1<br>(222 / 42.1) | 118 / 14.7<br>(118 / 14.7) | 118 / 14.7<br>(118 / 14.7) | 118 / 14.6<br>(118 / 14.7) |
| | All (log-uniform) | 159 / 25.6<br>(158 / 25.7) | 202 / 33.2<br>(200 / 33.4) | 202 / 33.4<br>(200 / 33.3) | 202 / 33.2<br>(200 / 33.0) |
| `mathri_logit_p2_x8` | (0, 1) | 357 / 40.8<br>(357 / 40.8) | 138 / 14.4<br>(138 / 14.4) | 139 / 14.4<br>(138 / 14.4) | 138 / 14.3<br>(139 / 14.3) |
| | All (log-uniform) | 226 / 24.5<br>(226 / 24.5) | 302 / 34.8<br>(301 / 34.7) | 301 / 35.0<br>(302 / 34.7) | 302 / 34.8<br>(302 / 34.8) |
| pxfm `f_logitf` | (0, 1) | 49.9 / 10.4 | 49.9 / 10.4 | 49.9 / 10.4 | 49.9 / 10.4 |
| | All (log-uniform) | 47.4 / 10.3 | 47.5 / 10.3 | 47.5 / 10.3 | 47.5 / 10.3 |
| `mathri_logitf_cr` | (0, 1) | 137 / 43.8<br>(137 / 43.8) | 248 / 252<br>(251 / 250) | 248 / 252<br>(248 / 252) | 249 / 253<br>(249 / 253) |
| | All (log-uniform) | 127 / 37.4<br>(127 / 37.4) | 238 / 241<br>(238 / 242) | 239 / 242<br>(239 / 242) | 239 / 241<br>(239 / 240) |
| `mathri_logitf_cr_x4` | (0, 1) | 221 / 43.6<br>(221 / 43.6) | 322 / 81.1<br>(321 / 81.2) | 321 / 81.2<br>(322 / 81.2) | 323 / 81.2<br>(323 / 81.0) |
| | All (log-uniform) | 145 / 25.6<br>(145 / 25.7) | 246 / 62.1<br>(246 / 62.1) | 246 / 62.2<br>(246 / 62.0) | 248 / 62.0<br>(247 / 62.0) |
| `mathri_logitf_cr_x8` | (0, 1) | 377 / 40.9<br>(377 / 40.8) | 499 / 61.2<br>(500 / 61.1) | 500 / 61.3<br>(500 / 61.2) | 509 / 62.5<br>(509 / 62.5) |
| | All (log-uniform) | 247 / 24.2<br>(247 / 24.1) | 365 / 44.4<br>(365 / 44.5) | 365 / 44.5<br>(366 / 44.5) | 375 / 45.6<br>(375 / 45.5) |
| `mathri_logitf_cr_x16` | (0, 1) | 760 / 46.1<br>(760 / 46.3) | 881 / 54.5<br>(884 / 54.5) | 885 / 54.7<br>(884 / 54.6) | 895 / 55.0<br>(896 / 55.2) |
| | All (log-uniform) | 482 / 28.7<br>(483 / 28.9) | 602 / 37.1<br>(605 / 37.2) | 606 / 37.2<br>(606 / 37.2) | 616 / 37.8<br>(615 / 37.7) |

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

Outside round-to-nearest, the binary64 `logistic` `_p2` and `logit` `_p2` run programs of the caller's mode, within 4 ulp with no axiom ([`Mathri/Special/Logistic/F64/AnyMode/`](../Mathri/Special/Logistic/F64/AnyMode/)): `logistic` from the FMA-free kernel of `exp`, and `logit` as `log` of the quotient `x/(1 - x)` corrected for its rounding, with its series next to 1/2.

## Tests

`tests/ext_logistic.c` (`tools/check_ext.py`): the public names against MPFR in the four modes, scalar and SPMD, with and without FMA: 11781060 results in each build for the binary32 functions, 18936736 with the binary64 ones.

Once, in round-to-nearest, `_cr` and `_in` on every binary32 `x` with `2^-28 ≤ |x| < 128` for `logisticf` and `log1pexpf` (587202560 inputs each) and with `0 < x < 1` for `logitf` (1065353215), against x87 extended precision, with MPFR where it does not decide: no difference.
