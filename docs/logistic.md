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
| `mathri_logistic_p2`, `mathri_log1pexp_p2`, `mathri_logit_p2` | within 2<sup>2</sup> ulp in every mode, outside round-to-nearest by programs of the caller's mode | none |

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_fermi_dirac_0` | [-π/2, π/2] | 113 / 42.5 | 113 / 42.7 | 113 / 42.6 | 113 / 42.4 |
| | All (log-uniform) | 86.6 / 32.4 | 86.5 / 32.5 | 86.7 / 32.4 | 86.8 / 32.4 |
| `mathri_log1pexp_p2` | [-π/2, π/2] | 163 / 53.9<br>(163 / 53.4) | 245 / 247<br>(247 / 248) | 246 / 247<br>(247 / 248) | 246 / 247<br>(247 / 248) |
| | All (log-uniform) | 58.1 / 30.0<br>(57.4 / 29.7) | 157 / 161<br>(157 / 161) | 157 / 161<br>(157 / 161) | 157 / 161<br>(157 / 161) |
| `mathri_log1pexp_p2_x2` | [-π/2, π/2] | 170 / 42.3<br>(168 / 42.3) | 258 / 131<br>(256 / 129) | 259 / 131<br>(256 / 130) | 259 / 131<br>(259 / 131) |
| | All (log-uniform) | 107 / 33.2<br>(107 / 33.1) | 200 / 101<br>(200 / 101) | 201 / 102<br>(200 / 101) | 200 / 102<br>(200 / 101) |
| `mathri_log1pexp_p2_x4` | [-π/2, π/2] | 204 / 37.3<br>(205 / 37.4) | 296 / 72.0<br>(296 / 71.5) | 297 / 72.0<br>(296 / 71.7) | 296 / 72.0<br>(296 / 71.6) |
| | All (log-uniform) | 162 / 30.6<br>(162 / 30.7) | 267 / 64.3<br>(268 / 64.6) | 267 / 64.3<br>(268 / 64.5) | 267 / 64.4<br>(268 / 64.5) |
| `mathri_log1pexp_p2_x8` | [-π/2, π/2] | 273 / 29.8<br>(272 / 29.7) | 370 / 45.5<br>(371 / 45.8) | 370 / 45.4<br>(371 / 45.7) | 370 / 45.4<br>(371 / 45.7) |
| | All (log-uniform) | 261 / 28.0<br>(259 / 28.0) | 359 / 44.0<br>(359 / 44.1) | 359 / 44.0<br>(359 / 44.1) | 359 / 44.0<br>(359 / 44.1) |
| GSL `gsl_sf_fermi_dirac_0` | [-π/2, π/2] | 119 / 45.4 | 120 / 45.4 | 120 / 45.5 | 119 / 45.3 |
| | All (log-uniform) | 94.9 / 35.6 | 94.5 / 35.1 | 94.5 / 35.1 | 93.9 / 35.2 |
| `mathri_log1pexpf_cr` | [-π/2, π/2] | 168 / 54.6<br>(168 / 54.8) | 283 / 284<br>(284 / 284) | 284 / 286<br>(285 / 285) | 284 / 286<br>(284 / 285) |
| | All (log-uniform) | 89.6 / 39.2<br>(89.4 / 39.4) | 202 / 206<br>(201 / 204) | 202 / 205<br>(201 / 204) | 202 / 207<br>(201 / 206) |
| `mathri_log1pexpf_cr_x4` | [-π/2, π/2] | 198 / 38.7<br>(198 / 38.6) | 305 / 77.1<br>(305 / 77.0) | 305 / 77.2<br>(305 / 77.0) | 305 / 76.8<br>(307 / 77.1) |
| | All (log-uniform) | 193 / 37.7<br>(193 / 37.7) | 297 / 75.2<br>(298 / 75.2) | 299 / 75.0<br>(299 / 75.2) | 299 / 75.0<br>(300 / 75.3) |
| `mathri_log1pexpf_cr_x8` | [-π/2, π/2] | 297 / 31.8<br>(304 / 32.1) | 410 / 50.6<br>(408 / 50.3) | 415 / 50.7<br>(409 / 50.4) | 423 / 52.0<br>(420 / 51.8) |
| | All (log-uniform) | 298 / 31.5<br>(306 / 32.2) | 413 / 50.8<br>(410 / 50.6) | 414 / 50.8<br>(410 / 50.6) | 426 / 52.0<br>(421 / 51.9) |
| `mathri_log1pexpf_cr_x16` | [-π/2, π/2] | 526 / 31.1<br>(518 / 31.1) | 662 / 40.7<br>(664 / 40.8) | 664 / 40.9<br>(665 / 41.1) | 675 / 41.5<br>(675 / 41.4) |
| | All (log-uniform) | 532 / 31.3<br>(522 / 31.2) | 665 / 40.9<br>(667 / 41.0) | 667 / 41.2<br>(669 / 41.3) | 678 / 41.6<br>(680 / 41.7) |
| pxfm `f_logistic` | [-π/2, π/2] | 68.8 / 12.2 | 68.8 / 12.3 | 68.2 / 12.1 | 68.2 / 12.1 |
| | All (log-uniform) | 23.8 / 17.2 | 23.6 / 17.0 | 23.4 / 17.0 | 23.6 / 17.0 |
| `mathri_logistic_p2` | [-π/2, π/2] | 79.6 / 12.6<br>(79.5 / 12.7) | 130 / 60.5<br>(130 / 60.0) | 130 / 60.5<br>(130 / 60.0) | 130 / 60.4<br>(130 / 60.1) |
| | All (log-uniform) | 24.8 / 18.8<br>(24.9 / 18.8) | 84.9 / 44.6<br>(84.6 / 44.7) | 77.5 / 25.7<br>(77.2 / 25.9) | 84.8 / 44.5<br>(84.6 / 44.6) |
| `mathri_logistic_p2_x2` | [-π/2, π/2] | 88.2 / 13.4<br>(88.2 / 13.4) | 114 / 16.8<br>(114 / 16.8) | 114 / 16.8<br>(114 / 16.8) | 114 / 16.8<br>(114 / 16.8) |
| | All (log-uniform) | 54.6 / 19.4<br>(54.6 / 19.4) | 122 / 28.8<br>(122 / 28.9) | 122 / 28.8<br>(122 / 28.9) | 122 / 28.8<br>(123 / 28.9) |
| `mathri_logistic_p2_x4` | [-π/2, π/2] | 116 / 12.9<br>(116 / 12.9) | 157 / 17.7<br>(158 / 17.7) | 157 / 17.7<br>(157 / 17.7) | 158 / 17.6<br>(158 / 17.7) |
| | All (log-uniform) | 94.1 / 14.1<br>(94.0 / 13.8) | 206 / 29.6<br>(206 / 29.4) | 206 / 29.3<br>(207 / 29.4) | 207 / 29.4<br>(207 / 29.4) |
| `mathri_logistic_p2_x8` | [-π/2, π/2] | 145 / 12.6<br>(145 / 12.6) | 174 / 15.1<br>(175 / 15.2) | 174 / 15.1<br>(175 / 15.1) | 174 / 15.1<br>(175 / 15.1) |
| | All (log-uniform) | 135 / 12.9<br>(133 / 12.7) | 262 / 25.7<br>(262 / 25.8) | 262 / 25.8<br>(261 / 25.7) | 262 / 25.8<br>(262 / 25.8) |
| pxfm `f_logisticf` | [-π/2, π/2] | 53.1 / 6.6 | 53.1 / 6.6 | 53.1 / 6.6 | 53.2 / 6.6 |
| | All (log-uniform) | 37.0 / 23.0 | 37.0 / 23.1 | 36.9 / 23.1 | 37.0 / 23.0 |
| `mathri_logisticf_cr` | [-π/2, π/2] | 106 / 27.7<br>(106 / 27.1) | 212 / 214<br>(212 / 213) | 213 / 212<br>(212 / 213) | 213 / 215<br>(213 / 214) |
| | All (log-uniform) | 44.6 / 36.3<br>(44.5 / 36.3) | 156 / 158<br>(156 / 158) | 157 / 159<br>(157 / 159) | 157 / 160<br>(157 / 160) |
| `mathri_logisticf_cr_x4` | [-π/2, π/2] | 121 / 17.2<br>(122 / 17.1) | 225 / 57.0<br>(225 / 57.2) | 224 / 57.6<br>(224 / 57.7) | 227 / 57.6<br>(227 / 57.6) |
| | All (log-uniform) | 174 / 39.9<br>(172 / 39.7) | 275 / 70.8<br>(276 / 71.0) | 275 / 70.9<br>(277 / 71.5) | 277 / 71.0<br>(278 / 72.0) |
| `mathri_logisticf_cr_x8` | [-π/2, π/2] | 171 / 15.0<br>(171 / 15.0) | 300 / 36.3<br>(301 / 36.3) | 300 / 36.4<br>(302 / 36.4) | 311 / 37.5<br>(311 / 37.6) |
| | All (log-uniform) | 376 / 44.0<br>(378 / 44.0) | 507 / 62.1<br>(507 / 62.1) | 508 / 62.2<br>(509 / 62.2) | 519 / 63.3<br>(518 / 63.3) |
| `mathri_logisticf_cr_x16` | [-π/2, π/2] | 276 / 15.7<br>(274 / 15.5) | 416 / 25.5<br>(421 / 25.7) | 422 / 25.6<br>(424 / 25.8) | 432 / 26.0<br>(433 / 26.3) |
| | All (log-uniform) | 754 / 45.6<br>(753 / 45.8) | 898 / 55.7<br>(900 / 55.8) | 899 / 55.6<br>(900 / 55.9) | 910 / 56.1<br>(913 / 56.2) |
| pxfm `f_logit` | (0, 1) | 92.9 / 36.1 | 93.3 / 36.2 | 93.5 / 36.2 | 93.5 / 36.2 |
| | All (log-uniform) | 81.3 / 26.0 | 81.2 / 25.9 | 81.3 / 25.9 | 81.3 / 25.9 |
| `mathri_logit_p2` | (0, 1) | 132 / 42.5<br>(132 / 42.4) | 67.6 / 15.7<br>(67.6 / 15.7) | 67.6 / 15.7<br>(67.6 / 15.7) | 67.6 / 15.7<br>(67.6 / 15.7) |
| | All (log-uniform) | 119 / 36.7<br>(120 / 36.3) | 79.3 / 24.0<br>(79.6 / 24.3) | 79.3 / 24.0<br>(78.8 / 23.9) | 79.3 / 24.0<br>(78.8 / 23.9) |
| `mathri_logit_p2_x2` | (0, 1) | 148 / 43.5<br>(148 / 43.5) | 79.4 / 13.5<br>(79.3 / 13.5) | 79.4 / 13.5<br>(79.3 / 13.5) | 79.4 / 13.5<br>(79.3 / 13.5) |
| | All (log-uniform) | 124 / 27.8<br>(124 / 27.7) | 117 / 26.5<br>(117 / 26.4) | 117 / 26.4<br>(117 / 26.4) | 117 / 26.4<br>(117 / 26.4) |
| `mathri_logit_p2_x4` | (0, 1) | 225 / 42.0<br>(225 / 41.9) | 120 / 14.1<br>(120 / 14.1) | 120 / 14.1<br>(120 / 14.1) | 120 / 14.0<br>(120 / 14.1) |
| | All (log-uniform) | 161 / 25.2<br>(161 / 25.2) | 211 / 33.4<br>(211 / 33.2) | 210 / 33.4<br>(210 / 33.2) | 211 / 33.4<br>(210 / 33.4) |
| `mathri_logit_p2_x8` | (0, 1) | 358 / 40.1<br>(354 / 39.5) | 142 / 13.2<br>(142 / 13.1) | 142 / 13.2<br>(142 / 13.2) | 142 / 13.2<br>(142 / 13.2) |
| | All (log-uniform) | 232 / 24.2<br>(225 / 23.5) | 311 / 32.9<br>(309 / 32.6) | 311 / 32.7<br>(309 / 32.5) | 311 / 32.8<br>(309 / 32.6) |
| pxfm `f_logitf` | (0, 1) | 49.9 / 10.4 | 49.9 / 10.4 | 49.9 / 10.4 | 49.9 / 10.4 |
| | All (log-uniform) | 47.4 / 10.3 | 47.5 / 10.3 | 47.5 / 10.3 | 47.5 / 10.3 |
| `mathri_logitf_cr` | (0, 1) | 140 / 43.6<br>(140 / 43.6) | 253 / 254<br>(254 / 254) | 252 / 255<br>(252 / 255) | 252 / 256<br>(253 / 256) |
| | All (log-uniform) | 128 / 37.2<br>(128 / 37.2) | 239 / 240<br>(242 / 240) | 240 / 243<br>(243 / 243) | 243 / 243<br>(243 / 241) |
| `mathri_logitf_cr_x4` | (0, 1) | 219 / 42.9<br>(223 / 43.4) | 323 / 81.2<br>(331 / 83.4) | 324 / 81.4<br>(332 / 83.5) | 325 / 81.5<br>(332 / 83.3) |
| | All (log-uniform) | 147 / 25.3<br>(147 / 25.4) | 247 / 62.5<br>(248 / 62.5) | 247 / 62.5<br>(248 / 62.5) | 249 / 62.6<br>(248 / 62.6) |
| `mathri_logitf_cr_x8` | (0, 1) | 366 / 40.1<br>(368 / 40.3) | 481 / 59.3<br>(482 / 60.0) | 482 / 59.4<br>(483 / 60.1) | 491 / 60.4<br>(494 / 61.0) |
| | All (log-uniform) | 231 / 23.5<br>(233 / 23.6) | 344 / 42.1<br>(346 / 42.7) | 345 / 42.3<br>(346 / 42.8) | 355 / 43.3<br>(357 / 43.8) |
| `mathri_logitf_cr_x16` | (0, 1) | 709 / 42.8<br>(695 / 41.9) | 831 / 51.3<br>(816 / 50.4) | 833 / 51.4<br>(817 / 50.5) | 843 / 52.0<br>(829 / 51.1) |
| | All (log-uniform) | 455 / 27.0<br>(441 / 26.1) | 583 / 35.8<br>(569 / 35.0) | 584 / 35.9<br>(570 / 35.1) | 594 / 36.5<br>(581 / 35.6) |

## Programs

All of them are compositions of a binary64 `e^x` (`E`), `log(1 + x)` (`L`) and `log x`. The binary64 programs run `mathri_exp_p0`, `mathri_log1p_p0` and `mathri_log_p0` without FMA, each within one ulp; they have no FMA, so each serves both ladders. The binary32 programs run the main paths alone, each with FMA and without (below). The formulas are chosen so that no step cancels:

    logistic x = 1/(1 + E(-x))
    log1pexp x = L(E(x))
    logit x    = -L((1 - 2x)/x)  for x < 1/2,   L((2x - 1)/(1 - x))  from 1/2 on

`log(1 + t)` for `t ≥ 0` passes on a relative error of `t` with a factor of at most about 1 (`Mathri.Special.Logistic.log1p_relK`), and `1 - 2x`, `2x - 1` and `1 - x` are rounded once from exact operands. The three kernels are within 2<sup>-50</sup> relatively (`Mathri/Special/Logistic/F64/Kernel.lean`).

### binary32

`Mathri/Special/Logistic/F32/Fn.lean`. The program finds one binary64 `v` in the cell of the 25-bit grid (binary32's values and their midpoints) that holds the exact value; `_cr` returns `v` rounded, `_in` its ends (`Mathri.Special.Logistic.posEnds`, `Mathri.F32.tail2FM`). In the directed modes `_cr` runs `_in` (`dirs32`).

    logistic   2^-15 ≤ |x| < 104            1/(1 + E(-min(x, 18))), or the value listed for x (17 inputs)
               0 < |x| < 2^-15              (1/2 + m/4) ∓ 2^-52, towards 1/2, where m = x,
                                            at least 2^-38 in magnitude
               |x| ≥ 104                    2^-200 below, 1 - 2^-40 above
    log1pexp   -104 < x < 24                the kernel, or the value listed for x (29 inputs)
               x ≤ -104                     2^-200
               x ≥ 24                       x; the ends are x and the next binary32
    logit      0 < x < 1, x ≠ 1/2           the kernel with its sign, or the value listed for x (51 inputs)

- `E` is the main path of `mathri_exp_p0`, with no range tests (`Mathri/Special/Logistic/F32/Exp.lean`): within 2<sup>-52</sup>, relatively, for `|y| ≤ 690`. `L(t)` is the main path of `mathri_log_p1` on `X = RN(1 + t)`, plus `T/X`, where `X + T = 1 + t` exactly (Fast2Sum), and `t(1 - t/2)` below `2^-30` (`Mathri/Special/Logistic/F32/Log.lean`): within 5.2·2<sup>-53</sup>, relatively, for `2^-901 ≤ t ≤ 2^1000`. It has no range tests either.
- `logistic` tests the word of `|x|` once for its main range, clamps at `18` with a select, and computes both arms outside it. `logit` chooses the operands of its quotient with selects.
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

Outside round-to-nearest, the binary64 `logistic` `_p2`, `log1pexp` `_p2` and `logit` `_p2` run programs of the caller's mode, within 4 ulp with no axiom ([`Mathri/Special/Logistic/F64/AnyMode/`](../Mathri/Special/Logistic/F64/AnyMode/)): `logistic` from the FMA-free kernel of `exp`, `log1pexp` by the steps of its program of round-to-nearest with `exp` and `log1p` of the caller's mode, and `logit` as `log` of the quotient `x/(1 - x)` corrected for its rounding, with its series next to 1/2.

## Tests

`tests/ext_logistic.c` (`tools/check_ext.py`): the public names against MPFR in the four modes, scalar and SPMD, with and without FMA: 11781060 results in each build for the binary32 functions, 18936736 with the binary64 ones.

Once, in round-to-nearest, `_cr` and `_in` on every binary32 `x` with `2^-28 ≤ |x| < 128` for `logisticf` and `log1pexpf` (587202560 inputs each) and with `0 < x < 1` for `logitf` (1065353215), against x87 extended precision, with MPFR where it does not decide: no difference. The present programs give the same bits as those on all 2^32 inputs, `_cr` and `_in`, with FMA and without (round-to-nearest).
