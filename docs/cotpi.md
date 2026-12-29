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
| `mathri_cotpif_p0` | [-π/2, π/2] | 48.6 / 6.3<br>(52.7 / 8.2) | 129 / 129<br>(136 / 138) | 128 / 129<br>(136 / 138) | 129 / 129<br>(136 / 137) |
| | All (log-uniform) | 45.0 / 15.4<br>(47.8 / 15.8) | 125 / 126<br>(128 / 130) | 125 / 126<br>(128 / 130) | 125 / 126<br>(128 / 130) |
| `mathri_cotpif_p0_x4` | [-π/2, π/2] | 53.8 / 3.9<br>(59.4 / 4.6) | 134 / 34.0<br>(141 / 36.2) | 134 / 34.1<br>(141 / 35.8) | 135 / 34.0<br>(140 / 35.8) |
| | All (log-uniform) | 55.4 / 5.1<br>(60.5 / 5.8) | 137 / 34.5<br>(142 / 35.9) | 137 / 34.5<br>(142 / 36.1) | 137 / 34.5<br>(142 / 36.1) |
| `mathri_cotpif_p0_x8` | [-π/2, π/2] | 78.3 / 3.8<br>(87.2 / 4.6) | 170 / 20.0<br>(177 / 20.7) | 170 / 20.0<br>(176 / 20.6) | 170 / 20.0<br>(176 / 20.5) |
| | All (log-uniform) | 80.9 / 4.2<br>(87.9 / 5.0) | 172 / 20.3<br>(179 / 21.3) | 172 / 20.3<br>(179 / 21.2) | 172 / 20.4<br>(179 / 21.1) |
| `mathri_cotpif_p0_x16` | [-π/2, π/2] | 86.1 / 3.8<br>(104 / 4.6) | 194 / 11.7<br>(202 / 12.1) | 194 / 11.7<br>(204 / 12.1) | 193 / 11.7<br>(204 / 12.1) |
| | All (log-uniform) | 92.3 / 4.1<br>(107 / 5.1) | 195 / 11.8<br>(205 / 12.3) | 195 / 11.8<br>(206 / 12.2) | 196 / 11.7<br>(206 / 12.3) |
| pxfm `f_cotpi` | [-π/2, π/2] | 69.2 / 13.4 | 69.2 / 13.2 | 69.2 / 13.2 | 69.2 / 13.2 |
| | All (log-uniform) | 52.9 / 19.1 | 52.9 / 19.3 | 52.9 / 19.4 | 53.0 / 19.3 |
| `mathri_cotpi_p0` | [-π/2, π/2] | 49.2 / 11.9<br>(99.1 / 23.9) | 132 / 134<br>(185 / 187) | 132 / 134<br>(185 / 186) | 132 / 134<br>(185 / 186) |
| | All (log-uniform) | 56.6 / 20.9<br>(59.6 / 21.5) | 137 / 138<br>(141 / 141) | 138 / 138<br>(141 / 141) | 138 / 139<br>(140 / 140) |
| `mathri_cotpi_p0_x2` | [-π/2, π/2] | 64.3 / 11.1<br>(105 / 20.4) | 149 / 75.7<br>(192 / 99.5) | 149 / 75.8<br>(193 / 98.8) | 149 / 75.7<br>(192 / 98.5) |
| | All (log-uniform) | 97.6 / 24.0<br>(102 / 24.4) | 176 / 89.0<br>(181 / 91.0) | 177 / 89.0<br>(181 / 90.8) | 177 / 89.1<br>(181 / 91.0) |
| `mathri_cotpi_p0_x4` | [-π/2, π/2] | 95.0 / 10.8<br>(154 / 20.1) | 187 / 43.9<br>(238 / 58.5) | 186 / 43.8<br>(238 / 57.9) | 186 / 44.0<br>(238 / 58.4) |
| | All (log-uniform) | 161 / 27.4<br>(168 / 28.6) | 264 / 62.9<br>(271 / 64.5) | 264 / 62.9<br>(272 / 64.5) | 264 / 62.8<br>(272 / 64.5) |
| `mathri_cotpi_p0_x8` | [-π/2, π/2] | 121 / 10.5<br>(193 / 19.4) | 221 / 26.6<br>(302 / 37.3) | 222 / 26.7<br>(302 / 37.2) | 222 / 26.4<br>(301 / 37.2) |
| | All (log-uniform) | 272 / 30.5<br>(289 / 33.1) | 389 / 47.8<br>(413 / 50.9) | 388 / 47.8<br>(412 / 50.7) | 388 / 47.8<br>(414 / 50.8) |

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
