# `mathri_sif_*` and `mathri_si_*`: `si`

`si x = Si(x) = ∫₀ˣ sin(t)/t dt`, the sine integral (`Mathri.Special.SinInt.siR`): odd, about `x` near `0`, and `π/2 - cos(x)/x`
for large `x`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_Si` | [-π/2, π/2] | 128 / 38.3 | 128 / 38.2 | 128 / 38.2 | 128 / 38.2 |
| | All (log-uniform) | 124 / 74.6 | 124 / 74.0 | 124 / 73.9 | 124 / 73.9 |
| Cephes `sicif` | [-π/2, π/2] | 57.3 / 57.1 | 57.9 / 57.7 | 57.9 / 57.7 | 58.1 / 57.7 |
| | All (log-uniform) | 63.7 / 53.8 | 63.7 / 54.4 | 63.8 / 54.2 | 63.8 / 54.2 |
| `mathri_sif_p0` | [-π/2, π/2] | 60.8 / 14.5<br>(72.4 / 18.0) | 139 / 139<br>(151 / 154) | 139 / 139<br>(151 / 154) | 139 / 139<br>(151 / 154) |
| | All (log-uniform) | 68.8 / 33.0<br>(79.1 / 39.8) | 143 / 143<br>(152 / 154) | 143 / 144<br>(152 / 154) | 143 / 143<br>(152 / 155) |
| `mathri_sif_p0_x4` | [-π/2, π/2] | 95.4 / 16.3<br>(105 / 18.9) | 178 / 45.9<br>(188 / 49.4) | 178 / 45.9<br>(189 / 49.1) | 177 / 45.9<br>(188 / 49.2) |
| | All (log-uniform) | 249 / 55.2<br>(298 / 67.8) | 328 / 83.6<br>(382 / 96.3) | 329 / 83.6<br>(381 / 96.5) | 329 / 83.6<br>(381 / 96.5) |
| `mathri_sif_p0_x8` | [-π/2, π/2] | 165 / 16.0<br>(183 / 18.3) | 262 / 31.5<br>(282 / 34.0) | 262 / 31.5<br>(282 / 33.8) | 263 / 31.6<br>(282 / 33.8) |
| | All (log-uniform) | 599 / 70.5<br>(716 / 85.6) | 697 / 85.5<br>(807 / 99.6) | 697 / 85.5<br>(808 / 99.4) | 695 / 85.5<br>(807 / 99.4) |
| `mathri_sif_p0_x16` | [-π/2, π/2] | 286 / 16.3<br>(429 / 25.1) | 387 / 23.5<br>(532 / 32.5) | 387 / 23.3<br>(532 / 32.5) | 388 / 23.4<br>(531 / 32.5) |
| | All (log-uniform) | 1491 / 92.1<br>(1892 / 117) | 1603 / 99.4<br>(1995 / 124) | 1600 / 99.4<br>(1993 / 124) | 1599 / 99.2<br>(1997 / 124) |
| GSL `gsl_sf_Si` | [-π/2, π/2] | 122 / 36.9 | 122 / 36.8 | 122 / 36.8 | 122 / 36.8 |
| | All (log-uniform) | 88.3 / 53.0 | 88.7 / 52.3 | 88.5 / 52.4 | 88.5 / 52.2 |
| Cephes `sici` | [-π/2, π/2] | 82.9 / 82.8 | 86.1 / 85.6 | 86.1 / 85.4 | 85.8 / 85.8 |
| | All (log-uniform) | 68.3 / 63.5 | 67.6 / 62.0 | 67.7 / 61.9 | 67.3 / 61.3 |
| `mathri_si_p0` | [-π/2, π/2] | 54.7 / 13.6<br>(66.8 / 16.6) | 132 / 136<br>(146 / 148) | 132 / 136<br>(146 / 148) | 132 / 135<br>(146 / 147) |
| | All (log-uniform) | 37.0 / 21.9<br>(40.9 / 22.7) | 122 / 125<br>(126 / 128) | 121 / 125<br>(125 / 129) | 121 / 125<br>(126 / 128) |
| `mathri_si_p0_x2` | [-π/2, π/2] | 68.0 / 16.8<br>(75.5 / 19.4) | 155 / 79.6<br>(164 / 83.8) | 155 / 79.0<br>(164 / 83.7) | 155 / 79.1<br>(165 / 83.5) |
| | All (log-uniform) | 57.3 / 19.3<br>(62.0 / 20.8) | 140 / 70.9<br>(145 / 74.6) | 140 / 70.8<br>(145 / 75.1) | 140 / 70.8<br>(145 / 74.5) |
| `mathri_si_p0_x4` | [-π/2, π/2] | 110 / 17.4<br>(120 / 19.8) | 203 / 47.9<br>(213 / 50.4) | 203 / 47.9<br>(213 / 50.4) | 204 / 47.9<br>(213 / 50.4) |
| | All (log-uniform) | 96.1 / 14.9<br>(110 / 17.8) | 188 / 44.1<br>(198 / 46.6) | 189 / 44.2<br>(198 / 46.7) | 189 / 44.2<br>(198 / 46.6) |
| `mathri_si_p0_x8` | [-π/2, π/2] | 161 / 15.8<br>(177 / 18.2) | 257 / 31.5<br>(283 / 34.4) | 257 / 31.3<br>(283 / 34.4) | 257 / 31.4<br>(284 / 34.4) |
| | All (log-uniform) | 177 / 19.5<br>(219 / 24.5) | 277 / 33.8<br>(321 / 39.5) | 277 / 33.8<br>(321 / 39.5) | 276 / 33.8<br>(321 / 39.5) |

## What they promise

`mathri_sif_p0` and `mathri_si_p0` are within an ulp on every finite input, subnormal ones included
(`Mathri.Special.Si.F32.P0.Gen.p0`, `Mathri.Special.Si.F64.P0.Gen.p0`). `±0` give `±0`, `±∞` give `±π/2` rounded to nearest,
NaN gives NaN. Every name `_p0`, `_p1`, … runs the one program of its format. The proofs are for round-to-nearest, and use
no axiom but Lean's three. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The binary64 program

On `a = |x|`, with the sign of `x` put back at the end (`Mathri/Special/Si/F64/Fn.lean`):

    a < 1/4         x + x·r, r = x²·(-1/18 + x²/600 - …)
    1/4 ≤ a < 8     the row of a: Si(c + z), z = a - c exact, 16 centers c to a binade
    8 ≤ a < 2^54    π/2 - (F·cos a + G·sin a)/a      F = a·f(a), G = a·g(a)
    2^54 ≤ a        π/2

`f(x) = ∫₀^∞ e^(-xt)/(1 + t²) dt` and `g(x) = ∫₀^∞ t·e^(-xt)/(1 + t²) dt` are the auxiliary functions. `F` and `G` vary slowly in
`u = 1/a`: a table of 17 rows for each, chosen by the leading bits of `u` and kept after those of `Si`, gives them as pairs of doubles. The sine and
cosine are those of `mathri_sincos_p0`, each within an ulp. The product is at most about `1/8` beside `π/2`, so that its
own error counts little.

The tables are written by [`tools/gen_sici64.py`](../tools/gen_sici64.py).

## The binary32 program

`mathri_sif_p0` calls the binary64 program and rounds its result once: a value within an ulp of binary64 rounds to one of
the two neighbours in binary32.

## The proof

* The rows below 8 are compared with the Taylor polynomials of the series of `Si` at their centers, in integers
  (`Mathri.Special.F64.LogRow.rowOK`).
* `f' = -g`, `g' = f - 1/x`, and both vanish at infinity: a pair of functions that satisfies these equations up to `R/x²` is
  within `R/x` of `(f, g)` (`Mathri.Special.SinInt.aux_approx`). Two polynomials in `1/x` do (`Mathri.Special.Si.F64.fg_spec`),
  and the rows of `F` and `G` are compared with them.
* The result is `Mathri.Special.Si.F64.siF_spec`.

## Tests

`tests/ext_si.c` compares both functions and their SPMD versions with MPFR on random inputs and at the ends of the program's
ranges (`tools/check_ext.py`). MPFR has no `Si`: `tests/ref_sici.h` sums its series, or the asymptotic series of `f` and `g`
beyond 250.
