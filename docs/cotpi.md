# `mathri_cotpif_*` and `mathri_cotpi_*`: `cotpi(x) = cot(πx) = 1/tan(πx)`

The poles are the integers and the zeros the halves of odd integers, all of them floating-point numbers. IEEE 754 does
not have this function; the signs are those of the reciprocal of its `tanPi`:

* at an integer `n ≥ 0`, `cotpi(+n)` is `+∞` for an even `n` and `-∞` for an odd one, and `cotpi(-n) = -cotpi(+n)`;
  so `cotpi(±0) = ±∞`;
* at `n + 1/2`, for any integer `n`, `+0` for an even `n` and `-0` for an odd one;
* infinities and NaN give NaN.

From `2^52` on (`2^23` in binary32) every number is an integer, from the next power of two on an even one. Near `0`
`cotpi x` is `1/(πx)`, which is beyond the largest finite number for the smallest `x` (`|x|` below about `2^-1025.7`,
`2^-129.7` in binary32): the result there is `±∞`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_cotpif` | [-π/2, π/2] | 45.0 / 7.0 | 44.9 / 7.0 | 45.4 / 7.0 | 45.0 / 7.0 |
| | All (log-uniform) | 38.6 / 19.0 | 38.7 / 18.8 | 38.6 / 18.8 | 38.7 / 18.8 |
| `mathri_cotpif_p0` | [-π/2, π/2] | 48.4 / 6.2<br>(52.8 / 8.2) | 129 / 134<br>(136 / 138) | 128 / 134<br>(136 / 138) | 130 / 134<br>(136 / 138) |
| | All (log-uniform) | 45.4 / 15.2<br>(48.1 / 15.6) | 125 / 126<br>(129 / 130) | 125 / 126<br>(128 / 130) | 125 / 126<br>(128 / 130) |
| `mathri_cotpif_p0_x4` | [-π/2, π/2] | 53.5 / 3.7<br>(58.7 / 4.7) | 135 / 34.0<br>(141 / 35.1) | 135 / 34.1<br>(141 / 35.1) | 135 / 34.0<br>(141 / 35.1) |
| | All (log-uniform) | 54.6 / 4.8<br>(60.6 / 5.6) | 135 / 34.2<br>(142 / 35.5) | 135 / 34.2<br>(142 / 35.5) | 135 / 34.2<br>(142 / 35.5) |
| `mathri_cotpif_p0_x8` | [-π/2, π/2] | 77.2 / 3.6<br>(85.7 / 4.4) | 173 / 19.8<br>(175 / 20.2) | 173 / 19.8<br>(175 / 20.2) | 173 / 19.8<br>(175 / 20.2) |
| | All (log-uniform) | 80.0 / 4.0<br>(90.7 / 4.8) | 174 / 20.3<br>(177 / 20.5) | 174 / 20.3<br>(177 / 20.6) | 174 / 20.3<br>(178 / 20.6) |
| `mathri_cotpif_p0_x16` | [-π/2, π/2] | 89.9 / 3.4<br>(98.2 / 4.4) | 195 / 11.7<br>(209 / 12.5) | 194 / 11.7<br>(212 / 12.6) | 195 / 11.6<br>(211 / 12.5) |
| | All (log-uniform) | 92.4 / 3.8<br>(105 / 4.7) | 196 / 11.9<br>(214 / 13.1) | 194 / 11.9<br>(215 / 13.1) | 196 / 11.9<br>(214 / 13.0) |
| pxfm `f_cotpi` | [-π/2, π/2] | 69.2 / 13.4 | 69.2 / 13.2 | 69.2 / 13.2 | 69.2 / 13.2 |
| | All (log-uniform) | 52.9 / 19.1 | 52.9 / 19.3 | 52.9 / 19.4 | 53.0 / 19.3 |
| `mathri_cotpi_p0` | [-π/2, π/2] | 50.0 / 12.1<br>(101 / 24.1) | 133 / 136<br>(188 / 190) | 133 / 136<br>(188 / 190) | 133 / 136<br>(188 / 190) |
| | All (log-uniform) | 56.8 / 20.9<br>(59.7 / 21.2) | 139 / 138<br>(142 / 141) | 139 / 138<br>(141 / 141) | 139 / 138<br>(141 / 141) |
| `mathri_cotpi_p0_x2` | [-π/2, π/2] | 62.5 / 10.1<br>(101 / 18.2) | 146 / 75.3<br>(187 / 94.5) | 146 / 75.2<br>(187 / 94.5) | 146 / 75.3<br>(187 / 94.5) |
| | All (log-uniform) | 97.4 / 23.9<br>(101 / 24.3) | 177 / 89.5<br>(182 / 91.6) | 177 / 89.3<br>(181 / 91.4) | 177 / 89.1<br>(181 / 91.5) |
| `mathri_cotpi_p0_x4` | [-π/2, π/2] | 93.0 / 10.1<br>(139 / 17.9) | 183 / 42.9<br>(231 / 55.7) | 183 / 42.9<br>(230 / 55.6) | 183 / 42.8<br>(231 / 55.7) |
| | All (log-uniform) | 157 / 27.4<br>(160 / 27.8) | 258 / 61.6<br>(262 / 62.6) | 259 / 61.9<br>(263 / 63.1) | 258 / 61.7<br>(263 / 62.6) |
| `mathri_cotpi_p0_x8` | [-π/2, π/2] | 118 / 9.4<br>(181 / 16.8) | 212 / 25.8<br>(282 / 34.7) | 213 / 25.7<br>(282 / 34.8) | 212 / 25.8<br>(282 / 34.7) |
| | All (log-uniform) | 263 / 29.0<br>(283 / 31.2) | 384 / 47.0<br>(411 / 50.2) | 385 / 47.0<br>(411 / 50.1) | 385 / 47.0<br>(411 / 50.2) |

## The binary32 program

`mathri_cotpif_p0` (`Mathri/Special/Cotpi/F32/Fn.lean`) is within an ulp off the poles and the zeros, with no axiom
(`Mathri.Special.Cotpi.F32.cFn_spec`). In binary64, with or without FMA, with one division and no table:

    |x| < 2^24    t = x - round(x)                        exact
                  round(((1/4 - z)·Q(z))/t)               z = t², Q of degree 7; ±∞ selected where t = 0
    otherwise     ±∞ of the sign of x; NaN for infinities and NaN

`(1/4 - t²)·Q(t²)` is near `t·cot(πt)`. The factor with the zeros `±1/2` is exact near them, so the value before the last
rounding is within `2^-26` relatively everywhere (`kV_err` in
[`Mathri/Special/Cotpi/F32/Ker.lean`](../Mathri/Special/Cotpi/F32/Ker.lean)), and at `±1/2` it is a zero of the sign
of `t`.

Outside round-to-nearest `mathri_cotpif_p0` runs `mathri_cotpif_p0_any` (`Mathri/Special/Cotpi/F32/Any.lean`, its value in `AnyVal.lean`), without a change of the mode: within an ulp off the poles and the zeros in every mode, the same special values, no axiom (`Mathri.Special.Cotpi.F32.Any.anyFn_spec`).

## The binary64 program

`mathri_cotpi_p0` (`Mathri/Special/Cotpi/F64/Fn.lean`) is within an ulp off the poles and the zeros, with no axiom
(`Mathri.Special.Cotpi.F64.cFn_spec`):

    2^-60 ≤ |x| < 2^43      -tan(πx + π/2)          the kernel of tanpi, half a period on
    2^43 ≤ |x| < 2^52       the same at x - 2·rint(x/2), which is exact and has the parity of x
    2^-1026 < |x| < 2^-60   1/(πx)
    |x| ≤ 2^-1026           ±∞                      the pole at ±0, or an overflow
    2^52 ≤ |x|              ±∞, NaN                 integers; NaN for infinities and NaN

* `tanpi` ([pi.md](pi.md)) writes `x = K/128 + t` and combines the row `K` of a table of sines and cosines with
  polynomials in `t`. Here the same kernel runs at the row `K + 64`, a quarter turn on, so that the zeros and the poles
  change places and the relative accuracy near them is that of `tanpi`. It shares the tables of `sin` and `sinpi`.
* The tiny `x` divide `1/π`, in two parts, by `x·2^542` and correct the quotient by its exact remainder; the scaling
  by `2^542` afterwards is exact or overflows ([`Mathri/Special/Cotpi/F64/Small.lean`](../Mathri/Special/Cotpi/F64/Small.lean)).

All but the first row are in a cold function.

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_cotpi.c` compares with MPFR (`cot(πr)` after the exact reduction of `x` modulo 2) in the four rounding
modes, scalar and SPMD, on random inputs of every magnitude, on the integers and half-integers up to 2000 with their
neighbours, signs included, around every power of two, and on the subnormal inputs, where `1/(πx)` overflows
(`tools/check_ext.py`).
