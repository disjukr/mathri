# `mathri_chif_*` and `mathri_chi_*`: `chi`

`chi x = Chi(x) = γ + ln x + ∫₀ˣ (cosh(t) - 1)/t dt`, the hyperbolic cosine integral, for `x > 0`. It increases from `-∞`,
vanishes at `0.52382257…` and is about `e^x/(2x)` for large `x`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_Chi` | (0, π/2] | 299 / 178 | 298 / 178 | 297 / 178 | 297 / 178 |
| | All (log-uniform) | 167 / 110 | 168 / 109 | 169 / 109 | 168 / 109 |
| Cephes `shichif` | (0, π/2] | 191 / 116 | 192 / 114 | 191 / 114 | 192 / 114 |
| | All (log-uniform) | 80.0 / 40.6 | 80.5 / 40.0 | 80.0 / 40.0 | 80.4 / 39.9 |
| `mathri_chif_p0` | (0, π/2] | 58.6 / 16.0<br>(73.7 / 20.3) | 138 / 140<br>(153 / 156) | 138 / 140<br>(153 / 156) | 138 / 140<br>(153 / 156) |
| | All (log-uniform) | 50.9 / 27.0<br>(61.3 / 32.3) | 138 / 140<br>(150 / 151) | 138 / 140<br>(150 / 151) | 138 / 140<br>(150 / 151) |
| `mathri_chif_p0_x4` | (0, π/2] | 119 / 20.7<br>(139 / 26.5) | 201 / 52.1<br>(225 / 57.8) | 202 / 52.3<br>(225 / 57.8) | 202 / 52.4<br>(224 / 57.8) |
| | All (log-uniform) | 142 / 32.4<br>(167 / 38.8) | 229 / 57.6<br>(257 / 64.4) | 229 / 57.6<br>(257 / 64.5) | 229 / 57.6<br>(257 / 64.4) |
| `mathri_chif_p0_x8` | (0, π/2] | 213 / 21.8<br>(264 / 28.4) | 309 / 37.6<br>(355 / 43.6) | 309 / 37.6<br>(354 / 43.7) | 310 / 37.6<br>(355 / 43.5) |
| | All (log-uniform) | 320 / 37.8<br>(385 / 45.1) | 417 / 50.7<br>(481 / 58.9) | 418 / 50.8<br>(480 / 58.8) | 417 / 50.8<br>(482 / 59.0) |
| `mathri_chif_p0_x16` | (0, π/2] | 423 / 23.4<br>(652 / 38.8) | 536 / 32.9<br>(758 / 46.6) | 536 / 32.9<br>(758 / 46.5) | 537 / 32.8<br>(756 / 46.6) |
| | All (log-uniform) | 705 / 42.7<br>(926 / 56.2) | 818 / 50.5<br>(1029 / 63.6) | 815 / 50.4<br>(1032 / 63.9) | 817 / 50.3<br>(1031 / 63.7) |
| GSL `gsl_sf_Chi` | (0, π/2] | 293 / 174 | 292 / 174 | 292 / 174 | 292 / 174 |
| | All (log-uniform) | 147 / 98.2 | 147 / 97.8 | 147 / 98.0 | 146 / 98.0 |
| Cephes `shichi` | (0, π/2] | 254 / 195 | 254 / 195 | 254 / 196 | 254 / 195 |
| | All (log-uniform) | 62.8 / 42.7 | 62.8 / 41.6 | 62.4 / 41.7 | 62.4 / 41.7 |
| `mathri_chi_p0` | (0, π/2] | 52.0 / 14.0<br>(67.6 / 19.3) | 135 / 135<br>(149 / 152) | 135 / 135<br>(149 / 152) | 135 / 135<br>(149 / 152) |
| | All (log-uniform) | 43.1 / 23.7<br>(53.5 / 28.4) | 134 / 133<br>(147 / 146) | 134 / 133<br>(147 / 146) | 134 / 133<br>(147 / 146) |
| `mathri_chi_p0_x2` | (0, π/2] | 79.6 / 18.9<br>(89.0 / 23.6) | 164 / 83.9<br>(177 / 90.3) | 164 / 83.8<br>(176 / 90.3) | 164 / 83.8<br>(177 / 90.3) |
| | All (log-uniform) | 86.2 / 24.1<br>(93.7 / 29.5) | 171 / 86.8<br>(180 / 91.8) | 171 / 86.9<br>(180 / 91.6) | 171 / 86.8<br>(180 / 91.7) |
| `mathri_chi_p0_x4` | (0, π/2] | 132 / 21.5<br>(156 / 27.4) | 226 / 54.0<br>(253 / 60.4) | 226 / 53.9<br>(253 / 60.7) | 226 / 53.9<br>(252 / 60.5) |
| | All (log-uniform) | 139 / 29.1<br>(167 / 36.6) | 235 / 55.8<br>(261 / 62.8) | 235 / 55.8<br>(261 / 62.8) | 235 / 55.5<br>(261 / 62.6) |
| `mathri_chi_p0_x8` | (0, π/2] | 205 / 21.4<br>(257 / 28.3) | 305 / 37.3<br>(357 / 43.4) | 305 / 37.1<br>(357 / 43.4) | 304 / 37.3<br>(357 / 43.4) |
| | All (log-uniform) | 269 / 31.8<br>(322 / 38.7) | 377 / 46.0<br>(435 / 53.3) | 377 / 46.0<br>(435 / 53.3) | 377 / 45.9<br>(435 / 53.3) |

## What they promise

`mathri_chif_p0` and `mathri_chi_p0` are within an ulp for every finite `x > 0` whose `Chi(x)` is below `2^128`
(`x < 93.94…`) or `2^1024` (`x < 717.04…`), next to the zero and for subnormal `x` included, and give `+∞` beyond
(`Mathri.Special.Chi.F32.P0.Gen.p0`, `Mathri.Special.Chi.F64.P0.Gen.p0`). `±0` give `-∞`, `+∞` gives `+∞`, NaN gives NaN.

`x < 0` gives NaN: `Chi` has a branch cut there, `Chi(-x) = Chi(x) ± iπ`. Libraries differ: Cephes, and SciPy with it, give
the real part `Chi(|x|)`.

Every name `_p0`, `_p1`, … runs the one program of its format. The proofs are for round-to-nearest, and use no axiom but
Lean's three. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The binary64 program

`Mathri/Special/Chi/F64/Fn.lean`:

    2^-1022 ≤ x < 1/4    γ + log x + x²·(1/4 + x²/96 + …)       the logarithm as a pair of doubles
    1/4 ≤ x < 22         the row of x: Chi(c + z), z = x - c exact; 16 centers c to a binade below 8, then c = k/4
    22 ≤ x < 718         Ei(x)/2 = h(1/x)/(2x)·e^x
    otherwise            out of line: subnormal x, 0, overflow, x < 0, infinities, NaN

From `1/4` on it is the program of `mathri_shi_p0` ([shi.md](shi.md)) with tables of its own
([`tools/gen_shichi64.py`](../tools/gen_shichi64.py)). As for `expint` ([expint.md](expint.md)), the row of the zero has the
double next to the zero as its center, so that the result keeps its relative accuracy.

## The binary32 program

`mathri_chif_p0` calls the binary64 program and rounds its result once (`Mathri/Special/Chi/F32/P0/Spec.lean`): a value
within an ulp of binary64 rounds to one of the two neighbours in binary32.

## The proof

As for `shi`, with `ln x` added to the series. The zero of `Chi` is nearly half an ulp away from the double next to it, so
that more numbers around it are checked one by one (`Mathri.Special.F64.LogRow.zero_ulp_wide`). `Chi(x) = (Ei(x) - E₁(x))/2`
for large `x`.

## Tests

`tests/ext_chi.c` compares both functions and their SPMD versions with the series in MPFR on random inputs, next to the zero
and at the ends of the program's ranges (`tools/check_ext.py`).
