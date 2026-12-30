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
| `mathri_sif_p0` | [-π/2, π/2] | 60.7 / 14.2<br>(73.3 / 17.4) | 139 / 139<br>(152 / 153) | 139 / 139<br>(151 / 153) | 139 / 139<br>(151 / 153) |
| | All (log-uniform) | 67.4 / 30.6<br>(76.2 / 35.2) | 140 / 142<br>(149 / 152) | 140 / 142<br>(149 / 152) | 140 / 142<br>(149 / 152) |
| `mathri_sif_p0_x4` | [-π/2, π/2] | 97.4 / 16.2<br>(106 / 19.1) | 177 / 46.3<br>(191 / 49.6) | 177 / 45.5<br>(190 / 49.6) | 177 / 45.7<br>(191 / 49.6) |
| | All (log-uniform) | 243 / 54.1<br>(293 / 66.8) | 325 / 82.8<br>(376 / 95.2) | 325 / 82.7<br>(375 / 95.0) | 325 / 82.9<br>(376 / 94.8) |
| `mathri_sif_p0_x8` | [-π/2, π/2] | 165 / 15.2<br>(184 / 18.2) | 261 / 31.5<br>(281 / 34.0) | 261 / 31.5<br>(281 / 34.0) | 260 / 31.4<br>(281 / 34.0) |
| | All (log-uniform) | 582 / 68.3<br>(711 / 83.7) | 676 / 83.3<br>(806 / 99.2) | 678 / 83.2<br>(807 / 99.2) | 677 / 83.4<br>(807 / 99.2) |
| `mathri_sif_p0_x16` | [-π/2, π/2] | 279 / 15.0<br>(428 / 24.9) | 382 / 23.2<br>(530 / 32.5) | 382 / 23.1<br>(530 / 32.5) | 382 / 23.1<br>(530 / 32.5) |
| | All (log-uniform) | 1418 / 86.9<br>(1823 / 112) | 1529 / 94.8<br>(1931 / 120) | 1528 / 94.6<br>(1933 / 120) | 1530 / 95.0<br>(1932 / 120) |
| GSL `gsl_sf_Si` | [-π/2, π/2] | 122 / 36.9 | 122 / 36.8 | 122 / 36.8 | 122 / 36.8 |
| | All (log-uniform) | 88.3 / 53.0 | 88.7 / 52.3 | 88.5 / 52.4 | 88.5 / 52.2 |
| Cephes `sici` | [-π/2, π/2] | 82.9 / 82.8 | 86.1 / 85.6 | 86.1 / 85.4 | 85.8 / 85.8 |
| | All (log-uniform) | 68.3 / 63.5 | 67.6 / 62.0 | 67.7 / 61.9 | 67.3 / 61.3 |
| `mathri_si_p0` | [-π/2, π/2] | 54.4 / 13.4<br>(67.3 / 16.1) | 134 / 136<br>(146 / 147) | 134 / 136<br>(146 / 147) | 134 / 136<br>(146 / 147) |
| | All (log-uniform) | 36.9 / 21.2<br>(40.8 / 21.5) | 122 / 124<br>(126 / 127) | 122 / 124<br>(126 / 127) | 122 / 124<br>(126 / 127) |
| `mathri_si_p0_x2` | [-π/2, π/2] | 68.0 / 16.6<br>(75.0 / 19.4) | 155 / 79.1<br>(164 / 83.8) | 155 / 79.5<br>(164 / 83.8) | 155 / 79.1<br>(164 / 83.8) |
| | All (log-uniform) | 56.9 / 19.1<br>(62.3 / 20.8) | 140 / 71.0<br>(145 / 74.5) | 140 / 71.0<br>(145 / 74.7) | 140 / 71.1<br>(145 / 74.5) |
| `mathri_si_p0_x4` | [-π/2, π/2] | 110 / 17.2<br>(121 / 19.8) | 204 / 48.0<br>(212 / 50.5) | 204 / 48.1<br>(212 / 50.3) | 204 / 48.0<br>(212 / 50.4) |
| | All (log-uniform) | 96.7 / 14.7<br>(110 / 18.5) | 185 / 43.5<br>(209 / 49.3) | 185 / 43.5<br>(209 / 49.2) | 185 / 43.4<br>(209 / 49.2) |
| `mathri_si_p0_x8` | [-π/2, π/2] | 160 / 14.8<br>(177 / 17.8) | 261 / 31.8<br>(280 / 34.2) | 261 / 31.9<br>(280 / 34.1) | 261 / 31.8<br>(280 / 34.1) |
| | All (log-uniform) | 177 / 18.7<br>(217 / 23.5) | 278 / 33.9<br>(317 / 39.0) | 278 / 33.9<br>(317 / 38.9) | 277 / 33.8<br>(316 / 39.0) |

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
