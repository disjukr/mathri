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
| `mathri_sif_p0` | [-π/2, π/2] | 60.6 / 14.5<br>(72.4 / 18.0) | 139 / 139<br>(151 / 154) | 139 / 139<br>(151 / 154) | 139 / 139<br>(147 / 150) |
| | All (log-uniform) | 68.9 / 33.0<br>(79.0 / 39.4) | 142 / 144<br>(151 / 155) | 142 / 144<br>(151 / 157) | 142 / 144<br>(151 / 156) |
| `mathri_sif_p0_x4` | [-π/2, π/2] | 97.5 / 16.1<br>(106 / 19.2) | 176 / 45.5<br>(190 / 49.6) | 176 / 45.3<br>(190 / 49.6) | 175 / 45.4<br>(190 / 49.5) |
| | All (log-uniform) | 253 / 56.6<br>(306 / 69.5) | 334 / 84.6<br>(387 / 98.0) | 334 / 84.6<br>(387 / 98.0) | 333 / 84.6<br>(387 / 97.8) |
| `mathri_sif_p0_x8` | [-π/2, π/2] | 167 / 16.6<br>(185 / 18.5) | 264 / 31.7<br>(279 / 33.6) | 264 / 31.5<br>(279 / 33.6) | 264 / 31.6<br>(279 / 33.6) |
| | All (log-uniform) | 609 / 71.9<br>(743 / 88.5) | 701 / 86.5<br>(838 / 103) | 705 / 86.6<br>(839 / 103) | 704 / 86.3<br>(839 / 103) |
| `mathri_sif_p0_x16` | [-π/2, π/2] | 290 / 16.4<br>(425 / 24.7) | 389 / 23.6<br>(532 / 32.6) | 390 / 23.6<br>(533 / 32.7) | 390 / 23.5<br>(533 / 32.7) |
| | All (log-uniform) | 1540 / 95.0<br>(1967 / 122) | 1647 / 102<br>(2070 / 129) | 1647 / 102<br>(2074 / 129) | 1648 / 102<br>(2072 / 129) |
| GSL `gsl_sf_Si` | [-π/2, π/2] | 122 / 36.9 | 122 / 36.8 | 122 / 36.8 | 122 / 36.8 |
| | All (log-uniform) | 88.3 / 53.0 | 88.7 / 52.3 | 88.5 / 52.4 | 88.5 / 52.2 |
| Cephes `sici` | [-π/2, π/2] | 82.9 / 82.8 | 86.1 / 85.6 | 86.1 / 85.4 | 85.8 / 85.8 |
| | All (log-uniform) | 68.3 / 63.5 | 67.6 / 62.0 | 67.7 / 61.9 | 67.3 / 61.3 |
| `mathri_si_p0` | [-π/2, π/2] | 54.6 / 13.6<br>(66.9 / 16.6) | 132 / 135<br>(144 / 147) | 132 / 135<br>(145 / 147) | 133 / 136<br>(145 / 147) |
| | All (log-uniform) | 36.9 / 22.0<br>(40.9 / 22.7) | 121 / 124<br>(124 / 126) | 120 / 124<br>(124 / 127) | 120 / 123<br>(124 / 126) |
| `mathri_si_p0_x2` | [-π/2, π/2] | 67.9 / 17.0<br>(76.0 / 19.4) | 154 / 79.3<br>(162 / 83.8) | 154 / 78.7<br>(162 / 83.9) | 154 / 79.2<br>(162 / 84.0) |
| | All (log-uniform) | 57.2 / 19.4<br>(62.3 / 20.9) | 140 / 71.2<br>(146 / 75.2) | 140 / 71.2<br>(146 / 75.2) | 140 / 71.1<br>(146 / 75.3) |
| `mathri_si_p0_x4` | [-π/2, π/2] | 111 / 17.3<br>(121 / 20.0) | 199 / 46.9<br>(211 / 50.3) | 199 / 46.8<br>(212 / 50.2) | 199 / 46.8<br>(212 / 50.4) |
| | All (log-uniform) | 96.6 / 15.2<br>(110 / 18.0) | 187 / 43.9<br>(201 / 47.8) | 187 / 43.8<br>(201 / 47.8) | 187 / 43.8<br>(200 / 47.8) |
| `mathri_si_p0_x8` | [-π/2, π/2] | 161 / 16.5<br>(179 / 18.5) | 262 / 32.0<br>(278 / 34.1) | 262 / 32.1<br>(279 / 34.1) | 262 / 32.0<br>(278 / 34.1) |
| | All (log-uniform) | 180 / 20.1<br>(223 / 25.0) | 282 / 34.4<br>(324 / 39.7) | 281 / 34.6<br>(323 / 39.6) | 282 / 34.5<br>(323 / 39.6) |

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
